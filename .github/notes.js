// Checks the notes: every formula parses, every link inside the repository
// goes somewhere, and every note is in the README.
// Run with: npm install --no-save mathjax-full@3.2.1 && node .github/notes.js

const fs = require('fs')
const path = require('path')
const { mathjax } = require('mathjax-full/js/mathjax.js')
const { TeX } = require('mathjax-full/js/input/tex.js')
const { SVG } = require('mathjax-full/js/output/svg.js')
const { liteAdaptor } = require('mathjax-full/js/adaptors/liteAdaptor.js')
const { RegisterHTMLHandler } = require('mathjax-full/js/handlers/html.js')
require('mathjax-full/js/input/tex/AllPackages.js')

RegisterHTMLHandler(liteAdaptor())

// only base and ams, so that a macro GitHub does not have is an error
const tex = new TeX({
  packages: ['base', 'ams'],
  formatError: (_, error) => { throw error },
})
const page = mathjax.document('', { InputJax: tex, OutputJax: new SVG() })

const root = path.join(__dirname, '..')
const read = file => fs.readFileSync(path.join(root, file), 'utf8')
const notes = ['.', 'terms', 'types', 'theorems'].flatMap(folder =>
  fs.readdirSync(path.join(root, folder))
    .filter(name => name.endsWith('.md'))
    .map(name => path.posix.join(folder, name)))

let wrong = 0
const fail = (file, message) => {
  wrong++
  console.log(`FAIL  ${file}: ${message}`)
}

// the name GitHub gives to a heading
const anchor = heading =>
  heading.trim().toLowerCase().replace(/[^\p{L}\p{N}\s_-]/gu, '').replace(/\s/g, '-')
const anchors = file =>
  [...read(file).matchAll(/^#+ (.*)$/gm)].map(match => anchor(match[1]))

let formulas = 0
let links = 0
for (const file of notes) {
  const text = read(file)
  for (const [, formula] of text.matchAll(/^```math\n([\s\S]*?)^```/gm)) {
    formulas++
    try {
      page.convert(formula, { display: true })
    } catch (error) {
      fail(file, `${error.message}\n${formula}`)
    }
  }
  for (const [, target] of text.matchAll(/\]\(([^)\s]+)\)/g)) {
    if (/^https?:/.test(target)) continue
    links++
    const [name, section] = target.split('#')
    const linked = name ? path.posix.join(path.posix.dirname(file), name) : file
    if (!fs.existsSync(path.join(root, linked))) fail(file, `no ${target}`)
    else if (section && !anchors(linked).includes(section)) fail(file, `no section ${target}`)
  }
}

const readme = read('README.md')
for (const file of notes)
  if (file !== 'README.md' && !readme.includes(`(${file})`)) fail(file, 'not in the README')

console.log(`${notes.length} notes, ${formulas} formulas, ${links} links, ${wrong} wrong`)
if (wrong > 0 || formulas === 0 || links === 0) process.exit(1)
