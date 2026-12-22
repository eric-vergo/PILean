// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
// PILean's page player: play and pause, a scrub bar with the steps marked, previous and next step,
// replay, for the animated pictures of a page. It moves the clock of an SVG element of the page
// (pauseAnimations, unpauseAnimations, setCurrentTime) and changes nothing inside the picture.
// It uses no network, runs no text as code and writes no markup: the captions are in the page
// already, and are only shown, hidden and copied as text.
// A film with the attribute data-once is played once: its animations freeze at its end, on the last
// picture, where it stops, and it starts again only when the reader asks. Every other film loops.
(function () {
  "use strict";
  var page = document.documentElement;
  var query = window.matchMedia ? window.matchMedia("(prefers-reduced-motion: reduce)") : null;
  // A film plays when half of it is in view (or it fills half of the window) and pauses when less
  // than a quarter is left.
  var ENTER = 0.5, LEAVE = 0.25, PARTS = [];
  for (var i = 0; i <= 20; i++) PARTS.push(i / 20);
  // The end of a cycle that repeats shows its start: the last moment shown is just before it.
  var BEFORE_END = 0.001;
  var films = [];

  // Motion is off: the page's switch, or the reader's system.
  function motionOff() {
    return page.getAttribute("data-motion") === "reduce" || !!(query && query.matches);
  }
  function number(el, name) {
    var text = el.getAttribute(name);
    return text === null || text.trim() === "" ? NaN : Number(text);
  }
  function list(nodes) { return Array.prototype.slice.call(nodes); }

  function setup(root) {
    if (root.classList.contains("pilean-player-live")) return;
    var stage = root.querySelector(".pilean-motion-stage");
    var box = root.querySelector(".pilean-player");
    if (!stage || !box) return;
    var svgs = list(stage.querySelectorAll("svg.pilean-motion-live"));
    var bar = box.querySelector("input[type=range]");
    var play = box.querySelector("[data-action=play]");
    var fill = box.querySelector(".pilean-player-fill");
    var status = box.querySelector(".pilean-player-status");
    var captions = list(box.querySelectorAll(".pilean-player-caption"));
    var duration = number(box, "data-duration"), first = number(box, "data-first");
    var once = box.hasAttribute("data-once"), poster = number(box, "data-poster");
    var last = Math.min(number(box, "data-last"), once ? duration : duration - BEFORE_END);
    var steps = captions.map(function (c) {
      return { start: number(c, "data-start"), time: number(c, "data-time"),
        words: c.getAttribute("data-say") || c.textContent };
    });
    var sound = first >= 0 && first < last && isFinite(poster) &&
      steps.every(function (s) { return isFinite(s.start) && isFinite(s.time); });
    if (!sound || !bar || !play || !svgs.length || !svgs[0].pauseAnimations ||
        !window.IntersectionObserver) return;

    var off = motionOff();
    var at = off ? poster : first;  // the time shown while the film is paused
    var running = false;            // whether the clocks run
    var wanted = !off;              // whether the film is to play while it is in view
    var stopped = false;            // whether the reader paused it
    var frame = 0;                  // the frame asked for, if one is pending
    var held = -1;                  // the step the reader asked for, while the film stands there
    var inView = false, scrubbing = false, current = -1, spoken = "";
    var shown = svgs[0];            // the rendition on screen (the other keeps the same time)

    function clamp(t) { return Math.min(last, Math.max(first, t)); }
    function now() {
      if (!running) return at;
      var t = shown.getCurrentTime();
      return once ? t : t - duration * Math.floor(t / duration);
    }
    function set(t) {
      svgs.forEach(function (s) { s.setCurrentTime(t); });
      // Firefox's clock has whole milliseconds. A time that it rounds down can be before a change
      // of the picture at that time, so it is then rounded up.
      if (shown.getCurrentTime() < t - 0.00005) {
        var up = Math.ceil(t * 1000) / 1000;
        svgs.forEach(function (s) { s.setCurrentTime(up); });
      }
    }
    // A film that is played once stands at its end.
    function ended() { return once && !running && at >= last; }
    function stepAt(t) {
      var k = steps.length ? 0 : -1;
      // a step begins just after its start, which may be the moment of the step before it
      steps.forEach(function (s, i) { if (t > s.start + 0.001) k = i; });
      return k;
    }
    function seek(t, step) {
      held = step === undefined ? -1 : step;
      at = clamp(t);
      set(at);
      paint();
    }
    function say(text) { if (status) status.textContent = text; }

    function paint() {
      // two steps can have one moment, so a step asked for is known by its number
      var t = clamp(now()), k = held < 0 ? stepAt(t) : held;
      bar.value = String(t);
      if (fill) fill.setAttribute("width", ((t - first) / (last - first) * 100).toFixed(3) + "%");
      if (k !== current) {
        captions.forEach(function (c, i) {
          c.classList.toggle("pilean-player-current", i === k);
        });
        current = k;
      }
      // While the film plays, the bar's words change with the step only, so that a screen reader
      // on the bar is not made to speak all the time.
      var step = k < 0 ? "" : "Step " + (k + 1) + " of " + steps.length;
      var seconds = (t - first).toFixed(1) + " of " + (last - first).toFixed(1) + " seconds";
      var words = running ? step || "Playing" : (step ? step + ", " : "") + seconds;
      if (words !== spoken) { bar.setAttribute("aria-valuetext", words); spoken = words; }
    }
    // At most one frame is pending, however often the film is paused and played before it comes.
    function next() { if (!frame) frame = window.requestAnimationFrame(tick); }
    function tick() {
      frame = 0;
      if (!running) return;
      // The picture is frozen from here on: the clock has nothing left to do.
      if (once && now() >= last) { stop(last); return; }
      paint();
      next();
    }
    function halt(t) {
      at = t;
      running = false;
      window.cancelAnimationFrame(frame);
      frame = 0;
      svgs.forEach(function (s) { s.pauseAnimations(); });
      set(at);
    }
    // Stops the film at t until the reader asks for more.
    function stop(t) { halt(t); wanted = false; stopped = true; settle(); }
    // Runs or pauses the clocks, as the reader, the view and the scrub bar ask.
    function settle() {
      var go = wanted && inView && !scrubbing && !document.hidden;
      if (go && !running) {
        // the seek also mends a picture that a browser left frozen while it was not drawn
        set(at);
        svgs.forEach(function (s) { s.unpauseAnimations(); });
        running = true;
        held = -1;
        next();
      } else if (!go && running) {
        halt(clamp(now()));
      }
      var label = running || (scrubbing && wanted) ? "Pause" : "Play";
      if (play.getAttribute("aria-label") !== label) {
        play.setAttribute("aria-label", label);
        play.title = label;
      }
      box.classList.toggle("pilean-player-running", label === "Pause");
      paint();
    }
    function start() {
      // at the end of a film that is played once there is nothing left to play but all of it
      if (ended()) at = first;
      wanted = true;
      stopped = false;
      inView = true;
      say("");
      settle();
    }
    function pause() { wanted = false; stopped = true; settle(); }
    function toggle() { if (running) pause(); else start(); }
    // The still of step k, paused, its caption said. The steps of a film that loops are counted
    // around; one that is played once has its first step before the first, its end after the last.
    function goTo(k) {
      var n = steps.length;
      if (!n) return;
      var past = once && k >= n;
      k = once ? Math.min(n - 1, Math.max(0, k)) : (k + n) % n;
      pause();
      seek(past ? last : steps[k].time, k);
      say(steps[k].words);
    }
    // The step before the one shown; from the end of a film played once, the last step, unless the
    // film ends there.
    function back() {
      var final = steps.length - 1;
      goTo(ended() && final >= 0 && steps[final].time < last - 0.001 ? final : current - 1);
    }

    box.addEventListener("click", function (ev) {
      var b = ev.target.closest ? ev.target.closest("[data-action]") : null;
      if (!b || !box.contains(b)) return;
      var a = b.getAttribute("data-action");
      if (a === "play") toggle();
      else if (a === "prev") back();
      else if (a === "next") goTo(current + 1);
      else if (a === "replay") { seek(first); start(); }
    });
    stage.addEventListener("click", toggle);

    bar.addEventListener("input", function () { seek(Number(bar.value)); });
    bar.addEventListener("pointerdown", function (ev) {
      if (ev.button !== 0) return;
      scrubbing = true;
      settle();
    });
    function release() {
      if (!scrubbing) return;
      scrubbing = false;
      settle();
    }
    window.addEventListener("pointerup", release);
    window.addEventListener("pointercancel", release);
    bar.addEventListener("change", release);
    bar.addEventListener("blur", release);

    root.addEventListener("keydown", function (ev) {
      if (ev.defaultPrevented || ev.ctrlKey || ev.metaKey || ev.altKey || ev.shiftKey) return;
      var onBar = ev.target === bar, nudge = Math.max(0.1, (last - first) / 50);
      switch (ev.key) {
        case " ":
          // a button takes the space itself
          if (ev.target.closest && ev.target.closest("button")) return;
          if (!ev.repeat) toggle();
          break;
        case "ArrowLeft": if (onBar) seek(now() - nudge); else back(); break;
        case "ArrowRight": if (onBar) seek(now() + nudge); else goTo(current + 1); break;
        case "ArrowDown": if (!onBar) return; seek(now() - nudge); break;
        case "ArrowUp": if (!onBar) return; seek(now() + nudge); break;
        case "PageDown": if (!onBar) return; back(); break;
        case "PageUp": if (!onBar) return; goTo(current + 1); break;
        case "Home": if (!onBar) return; seek(first); break;
        case "End": if (!onBar) return; seek(last); break;
        default: return;
      }
      ev.preventDefault();
    });

    var observer = new IntersectionObserver(function (entries) {
      var e = entries[entries.length - 1];
      var room = e.rootBounds ? e.rootBounds.height : window.innerHeight;
      var part = e.isIntersecting ?
        Math.max(e.intersectionRatio, room > 0 ? e.intersectionRect.height / room : 0) : 0;
      if (part >= ENTER) inView = true;
      else if (part < LEAVE) {
        inView = false;
        // with motion off, nothing starts by itself, also not what the reader started before
        if (off) wanted = false;
      }
      settle();
    }, { threshold: PARTS });

    films.push({
      settle: settle,
      paint: paint,
      choose: function () {
        shown = svgs.filter(function (s) {
          return window.getComputedStyle(s).visibility !== "hidden";
        })[0] || svgs[0];
      },
      motion: function () {
        if (motionOff() === off) return;
        off = !off;
        wanted = !off && !stopped;
        if (wanted && ended()) at = first;
        settle();
        if (off) seek(poster);
      }
    });

    svgs.forEach(function (s) { s.pauseAnimations(); });
    root.classList.add("pilean-player-live");
    var figure = root.closest("figure");
    if (figure) figure.classList.add("pilean-figure-player");
    // The controls take the keyboard; a click on the picture still gives it the focus.
    stage.tabIndex = -1;
    box.hidden = false;
    films[films.length - 1].choose();
    set(at);
    settle();
    observer.observe(stage);
  }

  function all(name) { return function () { films.forEach(function (f) { f[name](); }); }; }
  function begin() {
    list(document.querySelectorAll(".pilean-motion")).forEach(setup);
    if (!films.length) return;
    window.addEventListener("resize", all("choose"));
    // A browser that comes back to the page may have given the bars other values.
    window.addEventListener("pageshow", all("paint"));
    document.addEventListener("visibilitychange", all("settle"));
    if (query && query.addEventListener) query.addEventListener("change", all("motion"));
    new MutationObserver(all("motion")).observe(page,
      { attributes: true, attributeFilter: ["data-motion"] });
  }
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", begin);
  else begin();
})();
