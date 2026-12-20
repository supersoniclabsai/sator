// The same numerical oracle runs in JavaScriptCore on macOS and V8 on CI.
function exercise(modules) {
  let checks = 0;
  for (const {name, bytes, tests} of modules) {
    const image = new WebAssembly.Module(new Uint8Array(bytes));
    const entry = new WebAssembly.Instance(image).exports[name];
    if (typeof entry !== 'function') throw Error('missing ' + name);
    for (const [args, expected] of tests) {
      let value;
      try {
        value = entry(...args);
      } catch (e) {
        if (expected !== null || !(e instanceof WebAssembly.RuntimeError)) throw e;
        value = null;
      }
      if (value !== null && value < 0) value = value >>> 0;
      if (value !== expected) throw Error(name + '(' + args + '): ' + value + ' vs ' + expected);
      ++checks;
    }
  }
  return checks;
}
if (typeof require === 'function') {
  console.log(exercise(JSON.parse(require('node:fs').readFileSync(process.argv[2], 'utf8'))));
}
