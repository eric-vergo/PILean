// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
//
// Opens the animated files of scenes in a browser and compares what is on the screen with the
// pictures of the scene, drawn directly. The files come from
// `lake exe pilean-test --scene-web-out DIR`.
//
//   node tools/scene-browser-check.cjs DIR [--engine chromium|webkit|firefox]
//     [--shots OUT] [NAME...]
//
// It needs the `playwright` package where Node finds it (`NODE_PATH`) and its browser; nothing is
// installed or downloaded. For each scene, in the light and in the dark theme:
//   (a) with the clock set to each time of `scenes.json`, and to that time in the next cycle (a
//       scene that does not loop then shows its last picture, and going back from there works),
//       the screen is the picture of the scene, up to antialiasing: a channel of a pixel lies in the
//       range of the other picture's pixels at most one pixel away, widened by 40 levels;
//   (a') after the file has played to its end by its own clock, going back in time shows each
//       of these pictures again, the last one first (replay, scrubbing and steps back in a page);
//   (b) under reduced motion the screen is the poster, also after a second;
//   (c) in a page of the other color scheme, `data-theme` on the root of the page gives this theme;
//   (d) the file plays by itself, and the console has no message.
// The pictures are compared in the box of the scene on the page, which can be smaller than the
// window. Where a number or the list of shapes changes faster than the frames of a screen, the
// times are those of the frames of the file: `scenes.json` has these times.
// To show that the comparison can fail, differences are planted, and each must be reported:
//   the picture of the other theme;
//   a square of 4 pixels in the lower right corner of the picture of the file;
//   the picture of two frames later, where the file has its frames alone.
// `--shots OUT` writes the screenshots of (a).
'use strict';
const fs = require('fs');
const path = require('path');
const { pathToFileURL } = require('url');
const playwright = require('playwright');

const args = process.argv.slice(2);
const option = (name, value) => {
  const i = args.indexOf(name);
  return i < 0 ? value : args.splice(i, 2)[1];
};
const engine = option('--engine', 'chromium');
const shots = option('--shots', null);
const [dir, ...only] = args;
if (!dir || !['chromium', 'webkit', 'firefox'].includes(engine)) {
  console.error('usage: scene-browser-check.cjs DIR [--engine chromium|webkit|firefox] [--shots OUT] ' +
    '[NAME...]');
  process.exit(2);
}

/** The number of pixels of `a` or `b` that the other picture does not explain (runs in a page). */
async function unexplained([a, b]) {
  const read = async (data) => {
    const image = new Image();
    image.src = 'data:image/png;base64,' + data;
    await image.decode();
    const canvas = document.createElement('canvas');
    canvas.width = image.width;
    canvas.height = image.height;
    const context = canvas.getContext('2d', { willReadFrequently: true });
    context.drawImage(image, 0, 0);
    return context.getImageData(0, 0, image.width, image.height);
  };
  const [p, q] = [await read(a), await read(b)];
  if (p.width !== q.width || p.height !== q.height) return -1;
  const w = p.width, h = p.height;
  const outside = (x, y, s, t) => {
    const i = 4 * (y * w + x);
    if ([0, 1, 2].every((k) => Math.abs(s[i + k] - t[i + k]) <= 40)) return false;
    return [0, 1, 2].some((k) => {
      let lo = 255, hi = 0;
      for (let v = Math.max(0, y - 1); v <= Math.min(h - 1, y + 1); v++)
        for (let u = Math.max(0, x - 1); u <= Math.min(w - 1, x + 1); u++) {
          const c = t[4 * (v * w + u) + k];
          lo = Math.min(lo, c);
          hi = Math.max(hi, c);
        }
      return s[i + k] < lo - 40 || s[i + k] > hi + 40;
    });
  };
  let n = 0;
  for (let y = 0; y < h; y++)
    for (let x = 0; x < w; x++)
      if (outside(x, y, p.data, q.data) || outside(x, y, q.data, p.data)) n++;
  return n;
}

(async () => {
  const scenes = JSON.parse(fs.readFileSync(path.join(dir, 'scenes.json'), 'utf8'))
    .filter((s) => !only.length || only.includes(s.name));
  if (!scenes.length) throw new Error('no scene');
  if (shots) fs.mkdirSync(shots, { recursive: true });
  const browser = await playwright[engine].launch();
  let failed = 0, checked = 0;
  const check = (ok, what) => {
    checked++;
    if (!ok) { failed++; console.log('FAIL ' + what); }
  };
  const judge = await browser.newPage();
  const differ = async (a, b) =>
    judge.evaluate(unexplained, [a.toString('base64'), b.toString('base64')]);
  const open = async (options) => {
    const page = await browser.newPage({ viewport: { width: 1280, height: 720 }, ...options });
    const messages = [];
    page.on('console', (m) => messages.push(m.text()));
    page.on('pageerror', (e) => messages.push(String(e)));
    return { page, messages };
  };
  // The part of the window that the picture on the page covers.
  const shoot = async (page) => {
    const clip = await page.evaluate(() => {
      const b = document.querySelector('svg').getBoundingClientRect();
      const [x, y] = [Math.max(0, b.left), Math.max(0, b.top)];
      const [right, bottom] = [Math.min(innerWidth, b.right), Math.min(innerHeight, b.bottom)];
      return { x, y, width: right - x, height: bottom - y };
    });
    return page.screenshot({ clip });
  };
  let planted = 0;
  const reported = (n, what) => {
    planted++;
    check(n > 0, `${what} is not reported`);
  };
  const seek = async (page, t) => {
    await page.evaluate((t) => {
      const svg = document.querySelector('svg');
      svg.pauseAnimations();
      svg.setCurrentTime(t);
      return new Promise((done) => requestAnimationFrame(() => requestAnimationFrame(done)));
    }, t);
    return shoot(page);
  };
  for (const { name, cycle, loops, times, frames } of scenes) {
    const url = pathToFileURL(path.resolve(dir, name + '.svg')).href;
    const svg = fs.readFileSync(path.join(dir, name + '.svg'), 'utf8').replace(/^<\?xml[^>]*>\s*/, '');
    for (const theme of ['light', 'dark']) {
      const other = theme === 'light' ? 'dark' : 'light';
      const { page, messages } = await open({ colorScheme: theme });
      const direct = [];
      for (let i = 0; i < times.length; i++) {
        const still = (t) => pathToFileURL(path.resolve(dir, 'stills', `${name}-${i}-${t}.svg`)).href;
        await page.goto(still(theme));
        direct.push(await shoot(page));
        if (i === 0) {
          await page.goto(still(other));
          reported(await differ(direct[0], await shoot(page)) - 1000,
            `${name} ${theme}: the picture of the other theme`);
        }
      }
      const poster = direct.length - 1, last = poster - 1;
      await page.goto(url);
      for (let i = 0; i < poster; i++) {
        for (const t of [times[i], times[i] + cycle]) {
          const seen = await seek(page, t);
          const n = await differ(seen, direct[t === times[i] || loops ? i : last]);
          check(n === 0, `${name} ${theme} at ${t} s: ${n} pixels`);
          if (shots && t === times[i])
            fs.writeFileSync(path.join(shots, `${name}-${theme}-${String(i).padStart(2, '0')}.png`), seen);
        }
      }
      for (const i of frames)
        reported(await differ(await seek(page, times[i] + 2 / 60), direct[i]),
          `${name} ${theme} at ${times[i]} s: the picture of two frames later`);
      await seek(page, times[0]);
      await page.evaluate(() => {
        const svg = document.querySelector('svg');
        const { x, y, width, height } = svg.viewBox.baseVal;
        const mark = document.createElementNS('http://www.w3.org/2000/svg', 'rect');
        const at = { x: x + width - 6, y: y + height - 6, width: 4, height: 4, fill: '#ff00ff' };
        for (const k in at) mark.setAttribute(k, at[k]);
        svg.append(mark);
      });
      reported(await differ(await shoot(page), direct[0]),
        `${name} ${theme}: a square in the corner`);
      await page.goto(url);
      await page.evaluate((t) => {
        const svg = document.querySelector('svg');
        svg.setCurrentTime(t);
        svg.unpauseAnimations();
      }, Math.max(0, cycle - 0.1));
      await page.waitForFunction((t) => document.querySelector('svg').getCurrentTime() > t,
        cycle + 0.2);
      for (let i = last; i >= 0; i--) {
        const n = await differ(await seek(page, times[i]), direct[i]);
        check(n === 0, `${name} ${theme}: back from the end to ${times[i]} s: ${n} pixels`);
      }
      await page.goto(url);
      const clock = () => page.evaluate(() => document.querySelector('svg').getCurrentTime());
      const start = await clock();
      await page.waitForTimeout(200);
      check(await clock() > start, `${name} ${theme}: the file does not play by itself`);
      check(!messages.length, `${name} ${theme}: ${messages.join('; ')}`);
      await page.close();

      const reduced = await open({ colorScheme: theme, reducedMotion: 'reduce' });
      await reduced.page.goto(url);
      for (const wait of [0, 1000]) {
        await reduced.page.waitForTimeout(wait);
        const n = await differ(await shoot(reduced.page), direct[poster]);
        check(n === 0, `${name} ${theme}: ${n} pixels are not the poster under reduced motion`);
      }
      await reduced.page.close();

      const inPage = await open({ colorScheme: other });
      await inPage.page.setContent(`<!doctype html><html data-theme="${theme}"><style>body{margin:0}` +
        `svg{display:block}</style><body>${svg}</body></html>`);
      const n = await differ(await seek(inPage.page, times[1] ?? 0), direct[1] ?? direct[0]);
      check(n === 0, `${name}: ${n} pixels are not the ${theme} theme that the page asks for`);
      await inPage.page.close();
    }
  }
  await browser.close();
  console.log(`${engine}: ${checked - failed} of ${checked} checks hold for ${scenes.length} scenes, ` +
    `${planted} of them planted differences`);
  process.exit(failed ? 1 : 0);
})().catch((e) => { console.error(e); process.exit(1); });
