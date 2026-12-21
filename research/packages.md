# AREPO projects and unit tests

The [Cargo workflow](https://doc.rust-lang.org/cargo/guide/) groups project creation, checking, testing and installation. SATOR already has a declarative [build plan](build.md), a module resolver and a separate judgment for universal laws. Keep those boundaries. SATOR and AREPO share one implementation of project commands. OPERA still compiles the selected products and TENET still checks proof requests.

## Finite examples

Use a SATOR call and equality to describe each observation. A named test groups one or more observations. Read suites in filename order and cases in source order. Reject malformed suites before running any case, including empty tests and duplicate names in a suite. Bound the number of files, bytes and calls. A filter selects by name. An empty selection fails so that a misspelled filter cannot turn a CI job green. Listing reads the examples without executing them.

For a fixed project and entry, execution is the partial function from arguments to the result of `sator run`. Interpret a failed call as missing evidence for the expected result. A test passes exactly when every call returns the stated value. Use the same source snapshot, contracts, verification requirements, optimization and net limits as a normal run. Isolate evidence for different entries. Test inputs describe values only. They cannot supply command switches, file names or build instructions. Tests have no effect on the set of methods, laws, entry points or emitted bytes. A passing example says nothing about inputs outside the example. Use `law` and TENET for universal claims.

The [runner](../src/cli/arepo/testing.rs) reads the immediate `tests/*.sator` files beside a manifest or `main.sator`, plus `*_test.sator` companions of resolved local modules. Dependencies contribute definitions only. The test identifier combines the file stem and the quoted name with `::`. The suite can contain up to 1,024 files, 16 MiB of source and 4,096 calls. Each call fits on a single line of at most 64 KiB. A case stops at its first failing assertion. By default, later cases still run.

Each assertion has the form `entry(arguments) == expected`. Use zero or more comma-separated literals. The runner maps `true` and `false` to the command-line encodings 1 and 0. A bracketed list represents a single comma-separated argument or a row-major result. Compare the output's decimal values exactly, including the sign of zero. Equivalent decimal spellings like `2.0` and `2e0` compare equal. A test of the displayed result does not establish equality of floating-point bit patterns. Use a bit observation in the SATOR function when the representation matters. Scalar methods, recursive nets, numeric kernel entries, tensors and checked procedures use their normal run requirements. Raw streams, file arguments, foreign calls and HTTP requests are outside this example format.

## Source dependencies

Add a local project or a GitHub checkout by value. The explicit `add --github OWNER/REPO@TAG` command fetches the specified tag into a temporary directory and uses the same snapshot resolver. A package identity is a portable name, a numeric version and a SHA-256 digest of the snapshot. Record the exact identity in the manifest alongside local requires. Keep reachable source snapshots inside the consuming project under `vendor/`. This makes a checkout self-contained. Moving or editing the original project has no effect. Ordinary commands never read an external package directory, fetch a URL, resolve a version range or execute an installation hook.

Snapshot the source closure in resolver order with local headers removed. Keep the package's own dependency pins. Never import a dependency's build instructions. Reject packages with native links or separate verification requirements that would be lost in this transformation. Load each name once, accept a shared dependency only for the same identity, and reject cycles, name conflicts, missing files, changed bytes and paths outside the root. Apply the existing size, module and depth limits. All definitions enter SATOR's ordinary shared namespace. Check the resulting program under the consumer's own settings.

Publish new snapshots before updating the manifest. Never overwrite a different snapshot. Removing a pin edits only the manifest. An unused snapshot is inert. A digest detects drift relative to the reviewed manifest. Whoever can change the manifest can also change the pin. It supplies no evidence about the author or the correctness of the source.

The [resolver](../src/cli/arepo/dependencies.rs) expects a `dependency "name@major.minor.patch", "digest"` line outside the build block. The generated filename includes the first 12 hex digits of the digest. Validate all 64 digits against the UTF-8 snapshot after normalizing CRLF to LF. A snapshot includes the pins of direct dependencies and the package's combined SATOR source. A local `require` is resolved when creating the snapshot. On import, a snapshot containing another `require` or a build block is rejected. The project and package graphs share the 16 MiB input budget and 1,024-file limit. Dependency traversal is bounded to depth 128.

Both `add` and `remove` use the current directory unless given `--project DIR`. The source path for `add` is relative to the invoking directory. The command checks the imported unit and resolves the proposed graph before changing the manifest. Use `sator check` to check the consumer with its new dependencies. Repeating `add` for a name updates its direct pin. Unreferenced snapshots can remain after an update, removal or failed edit. No automatic pruning takes place.

## Commands on disk

Project creation uses exclusive writes. Initialization of an existing directory preserves its sources. Installing a command requires a named host binary and the successful staging of all requested products under the original build and verification settings. Install only the executable. Never launch it during installation. Keep an ownership record and check the current bytes before replacement or uninstall. An untracked file, edited executable or symbolic link is ineligible. Cleaning a project applies the same ownership check to its build products and leaves unrelated files alone.

[Project.lean](../proof/Project.lean) models finite test acceptance, dependency agreement and guarded updates. [Build.lean](../proof/Build.lean) covers staging and [Manifest.lean](../proof/Manifest.lean) covers discovery and settings. The filesystem, argument parser, snapshot construction, digest computation, compiler, process execution and concurrent changes to directories remain outside these models. Test the actual command line separately, including rejected inputs and failure preservation.

## Automation

Expose the resolved inputs, package pins, test files and planned output names as JSON for editors and build systems. This is a projection of the build plan without compilation, proof checking or publication. An unresolved input is an error. Keep machine-readable test results in the same order as the text report, retain a location and diagnostic on failure and use the same success condition. Distinguish discovery from execution and unexecuted tests from passes.

`sator metadata` and `sator test --json` emit a single object with `format_version` equal to 1. Metadata lists local sources and test paths, direct dependency names, the resolved packages and build settings. A null entry means the manifest leaves entry selection to the driver. Test reports contain a `tests` array with name, file, declaration line, status and optional error text. Status is `listed` for discovery and `ok`, `failed` or `skipped` for execution. Execution also returns counts under `summary`. A failed assertion produces the report on standard output and an unsuccessful exit status. Project errors, invalid suites and empty selections fail before a report can be produced.

## AREPO v1 index and mirrors

A registry is a directory that can be shared as a Git repository. Clone or update a trusted index separately. Pass its root with `--index DIR`. There is no default registry, automatic fallback or version negotiation. Each registry controls its own namespace. Maintainers should verify publisher ownership and review new entries. Treat accepted versions as immutable.

Store one UTF-8 JSON object per release at `v1/<lowercase-name>/<major.minor.patch>.json` (maximum 16 KiB). All six fields are required strings. No extra fields are accepted. For example, the following illustrates the layout with placeholder hashes.

```json
{
  "name": "math",
  "version": "0.1.0",
  "github": "example/math",
  "tag": "v0.1.0",
  "commit": "0123456789abcdef0123456789abcdef01234567",
  "sha256": "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
}
```

Use the exact manifest name for installation. The tag is the literal prefix `v` followed by the package version. The commit is the full Git object ID after peeling the tag. The lowercase SHA-256 covers the normalized AREPO source snapshot described above. Generate entries with `publish --github OWNER/REPO --index DIR`. The tag push precedes local entry creation. If writing fails, correct the directory and retry from the same commit. Index submission is separate.

A mirror serves Git over HTTPS at `$SATOR_GITHUB_MIRROR/OWNER/REPO.git`. Preserve tag names, commits and reachable objects, and support shallow fetches. The setting affects imports only. Indexed imports check all six fields before editing the project. Direct GitHub imports trust the selected server for the initial tag resolution. Keep the index under independent trusted control when using a third-party mirror.
