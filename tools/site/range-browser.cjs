// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
// Run with Playwright and Chromium available: node tools/site/range-browser.cjs _out/html-multi

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const { chromium } = require('playwright');

const site = fs.realpathSync(process.argv[2]);
const origin = 'https://manual.invalid';
const chapter = 'The-TikZ-and-Manim-Range';

// Read the tagged sections and ordered cells that range-page.py writes from TIKZ-RANGE.md.
// Keep the table heading as well as the page tag. Several sections have identical headers.
function sourcePages() {
  const source = fs.readFileSync('manual/PILeanManual/Range.lean', 'utf8');
  const pages = new Map();
  let tables, heading;
  const block = /^(#+) .+\n%%%\ntag := "([^"]+)"|^:::table \+header\n([\s\S]*?)^:::$/gm;
  for (const [, level, tag, body] of source.matchAll(block)) {
    if (tag) {
      heading = tag;
      if (level === '#') {
        assert.ok(!pages.has(tag), 'duplicate source section ' + tag);
        tables = [];
        pages.set(tag, tables);
      }
    } else {
      const rows = body.split(/^\*\n/m).slice(1).map(row =>
        row.split(/^  \* /m).slice(1).map(cell =>
          cell.replaceAll('`', '').replace(/\s+/g, ' ').trim()));
      tables.push({ heading, rows });
    }
  }
  assert.ok([...pages.values()].some(tables => tables.length), 'missing range source tables');
  return pages;
}

// Fulfill only requests for files inside the generated manual, including directory indexes.
async function serve(route) {
  const url = new URL(route.request().url());
  if (url.origin !== origin) return route.abort();
  let file = path.join(site, decodeURIComponent(url.pathname));
  if (file.endsWith(path.sep)) file += 'index.html';
  if (!fs.existsSync(file) || !fs.realpathSync(file).startsWith(site + path.sep)) {
    return route.abort();
  }
  return route.fulfill({ path: file });
}

// Check the actual rendered cells, including labels from the stylesheet with scripting off.
function inspect(stacked) {
  const tables = document.querySelectorAll('main table.tabular');
  const issues = [];
  const inventory = [];

  // The range layout uses no shaped clips or masks on data or visible labels. Only the native
  // column headers of stacked tables are deliberately clipped. This checks geometry, not paint
  // order, contrast or occlusion by other elements.
  function masked(style) {
    return style.clipPath !== 'none' || style.maskImage !== 'none' ||
      (['absolute', 'fixed'].includes(style.position) && style.clip !== 'auto');
  }

  // The page scrolls vertically. Intersect its reachable area with each overflow clip, once
  // per ancestor. Text below the fold must still fit the viewport horizontally.
  const clips = new WeakMap();
  const page = {
    left: 0, right: document.documentElement.clientWidth,
    top: -scrollY, bottom: document.scrollingElement.scrollHeight - scrollY
  };
  function clip(node) {
    if (!node) return page;
    if (clips.has(node)) return clips.get(node);
    const limit = { ...clip(node.parentElement) };
    const style = getComputedStyle(node);
    if (masked(style)) limit.masked = true;
    const paint = /\b(paint|strict|content)\b/.test(style.contain);
    if (paint || style.overflowX !== 'visible' || style.overflowY !== 'visible') {
      const box = node.getBoundingClientRect();
      if (paint || style.overflowX !== 'visible') {
        const left = box.left + node.clientLeft;
        limit.left = Math.max(limit.left, left);
        limit.right = Math.min(limit.right, left + node.clientWidth);
      }
      if (paint || ['hidden', 'clip'].includes(style.overflowY)) {
        const top = box.top + node.clientTop;
        limit.top = Math.max(limit.top, top);
        limit.bottom = Math.min(limit.bottom, top + node.clientHeight);
      }
    }
    clips.set(node, limit);
    return limit;
  }

  // Inspect line fragments rather than the enclosing cell, which can survive an empty clip.
  // Client dimensions round to whole CSS pixels.
  function clippedText(cell) {
    const walker = document.createTreeWalker(cell, NodeFilter.SHOW_TEXT);
    const range = new Range();
    for (let text = walker.nextNode(); text; text = walker.nextNode()) {
      if (!text.data.trim()) continue;
      const limit = clip(text.parentElement);
      if (limit.masked) return true;
      range.selectNodeContents(text);
      const boxes = [...range.getClientRects()].filter(box => box.width && box.height);
      if (!boxes.length || boxes.some(box => box.left < limit.left - 1 ||
          box.right > limit.right + 1 || box.top < limit.top - 1 ||
          box.bottom > limit.bottom + 1)) return true;
    }
    return false;
  }

  for (const table of tables) {
    const heading = table.closest('section').querySelector(':scope > :is(h1, h2)').id;
    const rows = Array.from(table.rows, row =>
      Array.from(row.cells, cell => cell.textContent.replace(/\s+/g, ' ').trim()));
    inventory.push({ heading, rows });
    const headers = Array.from(table.tHead.rows[0].cells, cell => cell.textContent.trim());
    // Layout boxes and textContent survive invisible rows and transparent ancestors.
    const visibility = { opacityProperty: true, visibilityProperty: true };
    for (const node of table.querySelectorAll('tr, th, td, th *, td *')) {
      if (!node.checkVisibility(visibility) ||
          node.closest('[hidden], [inert], [aria-hidden="true" i]')) {
        issues.push('hidden content ' + heading + ' ' + node.textContent.trim().slice(0, 32));
        break;
      }
    }
    const bounds = table.getBoundingClientRect();
    if (bounds.left < 0 || bounds.right > innerWidth + 1 ||
        bounds.width > table.parentElement.clientWidth + 1) issues.push('table overflow');
    const repeated = stacked && headers.length >= 4;
    for (const cell of table.querySelectorAll(repeated ? 'tbody td' : 'th, td')) {
      if (clippedText(cell)) {
        issues.push('clipped text ' + heading + ' ' + cell.textContent.trim().slice(0, 32));
        break;
      }
      if (cell.tagName === 'TH') continue;
      const box = cell.getBoundingClientRect();
      if (!box.width || !box.height || cell.scrollWidth > cell.clientWidth + 1) {
        issues.push('clipped cell ' + cell.textContent.slice(0, 32));
      }
      if (repeated) {
        const label = getComputedStyle(cell, '::before');
        const expected = headers[cell.cellIndex];
        if (masked(label) || label.content !== JSON.stringify(expected) + ' / ""' ||
            label.display === 'none' || label.visibility !== 'visible' || label.opacity === '0') {
          issues.push('expected ' + expected + ', got ' + label.content);
        }
      }
    }
    for (const code of table.querySelectorAll('td code')) {
      // Longer examples may need emergency wrapping in desktop columns.
      if (code.textContent.length > (stacked ? 24 : 10) || /\s/.test(code.textContent)) continue;
      const text = new Range();
      text.selectNodeContents(code);
      if (text.getClientRects().length !== 1) issues.push('split ' + code.textContent);
    }
  }
  return { tag: document.querySelector('main h1').id, inventory, issues: issues.slice(0, 4) };
}

// Check each table's accessible roles independently of the DOM inventory. A clipped native
// header in the narrow layout still has to be exposed as a column header.
async function checkRoles(page, tables) {
  const rendered = page.locator('main table.tabular');
  assert.equal(await rendered.and(page.getByRole('table')).count(), tables.length);
  for (const [index, { heading, rows }] of tables.entries()) {
    const table = rendered.nth(index);
    const counts = await Promise.all(['row', 'columnheader', 'cell'].map(role =>
      table.getByRole(role).count()));
    const cells = rows.slice(1).reduce((total, row) => total + row.length, 0);
    assert.deepEqual(counts, [rows.length, rows[0].length, cells], heading + ' accessible roles');
  }
}

// Hide content without changing the source text, then restore the untouched page between cases.
async function checkHiddenContent(page, tables) {
  const row = 'main table.tabular tbody tr:nth-child(2)';
  for (const [selector, attribute, value, issuePrefix = 'hidden content'] of [
    ['main table.tabular tbody', 'style', 'clip-path:inset(50%)', 'clipped text'],
    [row + ' td', 'style', 'clip-path:circle(0)', 'clipped text'],
    [row + ' td p', 'style', 'overflow:hidden;height:1px', 'clipped text'],
    [row + ' td p', 'style', 'transform:translateX(-100vw)', 'clipped text'],
    [row, 'style', 'visibility:hidden'],
    [row, 'hidden', ''],
    [row + ' td', 'inert', ''],
    [row + ' td', 'aria-hidden', 'true'],
    [row + ' td p', 'style', 'opacity:0'],
    ['main', 'style', 'opacity:0'],
    ['main', 'aria-hidden', 'true'],
    [row + ' td', 'role', 'presentation']
  ]) {
    const target = page.locator(selector).first();
    const original = await target.getAttribute(attribute);
    try {
      await target.evaluate((node, [key, val]) => node.setAttribute(key, val), [attribute, value]);
      if (attribute === 'role') {
        await assert.rejects(checkRoles(page, tables), /accessible roles/);
      } else {
        if (value === 'visibility:hidden') {
          await assert.rejects(checkRoles(page, tables), /accessible roles/);
        }
        const result = await page.evaluate(inspect, true);
        assert.ok(result.issues.some(issue => issue.startsWith(issuePrefix)),
          'undetected ' + selector + ' ' + attribute + '=' + value);
      }
    } finally {
      await target.evaluate((node, [key, val]) => {
        if (val === null) node.removeAttribute(key);
        else node.setAttribute(key, val);
      }, [attribute, original]);
    }
  }
}

// Visit each section and check the first capability by its accessible header and cell names.
async function check(browser, colorScheme, javaScriptEnabled) {
  const context = await browser.newContext({
    colorScheme, javaScriptEnabled, offline: true, serviceWorkers: 'block'
  });
  await context.route('**/*', serve);
  const page = await context.newPage();
  const expected = sourcePages();
  let count = 0;
  let found = false;
  for (const section of fs.readdirSync(path.join(site, chapter))) {
    if (!fs.existsSync(path.join(site, chapter, section, 'index.html'))) continue;
    await page.goto([origin, chapter, section, ''].join('/'));
    const tag = await page.locator('main h1').first().getAttribute('id');
    const tables = expected.get(tag);
    assert.ok(tables, 'unexpected or repeated section ' + tag);
    expected.delete(tag);
    for (const [width, media] of [[320, 'screen'], [390, 'screen'], [1440, 'screen'],
                                  [768, 'print']]) {
      await page.setViewportSize({ width, height: 844 });
      await page.emulateMedia({ media });
      await page.evaluate(() => document.fonts.ready.then(() => true));
      const result = await page.evaluate(inspect, media === 'print' || width <= 390);
      assert.deepEqual(result.issues, [], section + ' ' + width + ' ' + result.issues.join(', '));
      assert.equal(result.tag, tag);
      assert.deepEqual(result.inventory, tables, section + ' table contents at ' + width);
      await checkRoles(page, tables);
      if (tag === 'range-counts' && width === 390 &&
          !javaScriptEnabled && colorScheme === 'light') {
        await checkHiddenContent(page, tables);
      }
      count += result.inventory.length;
      if (section.startsWith('Table-1_')) {
        found = true;
        const table = page.locator('main table.tabular').first();
        const tree = await table.ariaSnapshot();
        assert.match(tree, /- table:/);
        assert.match(tree, /columnheader "Capability"/);
        assert.match(tree, /cell "Move-to and line-to"/);
        assert.match(tree, /cell "Path Specifications, The Move-To and Line-To Operations"/);
        assert.ok(await table.getByText('Picture.Path.lineTo', { exact: true }).count());
        if (width === 1440) {
          assert.ok(await table.getByRole('columnheader', { name: 'Capability' })
            .evaluate(header => {
              const text = new Range();
              text.selectNodeContents(header.querySelector('p'));
              return text.getClientRects().length === 1 && header.offsetWidth >= header.scrollWidth;
            }));
        }
      }
    }
  }
  assert.deepEqual([...expected.keys()], [], 'missing range sections');
  assert.ok(found, 'missing first capability table');
  console.log(colorScheme, { javaScriptEnabled, tableChecks: count });
  await context.close();
}

// Exercise the same pages under each theme and script setting.
async function run() {
  const browser = await chromium.launch({ executablePath: process.env.CHROMIUM });
  try {
    for (const theme of ['light', 'dark']) {
      for (const scripts of [false, true]) await check(browser, theme, scripts);
    }
  } finally {
    await browser.close();
  }
}

run().catch(error => { console.error(error); process.exitCode = 1; });
