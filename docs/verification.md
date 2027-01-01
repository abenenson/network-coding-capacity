# Checking the network coding theorems

Run the commands from the repository root with the [pinned Lean toolchain](../lean-toolchain)
and [dependency manifest](../lake-manifest.json). The check script uses Bash.

## Build the library, its client and the challenge

```sh
lake exe cache get
bash scripts/check.sh
```

[The script](../scripts/check.sh) scans the proof sources and client, then
builds [NetworkCoding](../NetworkCoding.lean) and [Verify](../Verify.lean)
with warnings treated as errors. The client applies the theorems to stated
targets and audits the axiom dependencies of imported library declarations,
including generated ones. It allows only `propext`, `Quot.sound` and
`Classical.choice`.

## Compare the two existence statements in Theorem 1

[Challenge.lean](../Challenge.lean) defines networks, local codes, joint
success and the three rate sets over Mathlib alone. The default build
excludes the challenge. [comparator.json](../comparator.json) compares its
two guarded statements with the [proofs](../NetworkCoding/Irrational/Existence.lean)
in `NetworkCoding`.

* `NetworkCoding.exists_broadcast_network` gives a network with 99 vertices,
  259 edges and a single broadcast edge between the encoder and relay.
  There are 36 sources and 61 sinks. Its common capacity is $1/(27-c)$,
  where $c=(\sqrt{5}-1)/4$.
* `NetworkCoding.exists_two_pair_network` gives a network with 240 vertices,
  651 edges and a bijection between two sinks and two sources. Its common
  capacity is $73/2+c/4=(583+\sqrt{5})/16$. At widths 1 through 122, the
  greatest common zero-error message length on each alphabet is the floor
  of capacity times width. It is 256 at width 7 and 951 at width 26.

Each statement requires a single network for every alphabet, field and
block length. The comparison checks existence and the specified structural
properties. To inspect the individual side lists and the wiring in Figure 1,
see the [broadcast graph](../NetworkCoding/Irrational/GroupNetwork/Graph.lean)
and the [two-pair graph](../NetworkCoding/Irrational/TwoPair/Graph.lean)
used as witnesses. [Verify](../Verify.lean) checks the concrete results.

In both statements the success bound applies to arbitrary codes.
For each accuracy the same integer matrices work for every modulus of at
least two and every finite field. The zero-error and limiting reliable
rates use a fixed finite alphabet. The vector-linear supremum uses zero
error over a fixed finite field. No finite exact block attains the limit.

The positive-length rate sets exclude empty messages. The general
[capacity definition](../NetworkCoding/Capacity.lean) allows zero rate
and takes a supremum over the alphabets `Fin (n + 2)`. The width results
concern equal message lengths. The comparison makes no claim about the
optimum at width 123. For unequal lengths, rational scaling, finite linear
programs and the other results, see the [theorem map](../THEOREMS.md).

## Check the guards and compare the proofs

The same `bash scripts/check.sh` command checks that the challenge has
exactly two guarded proof placeholders and imports only Mathlib. It also
checks that no other Lean source imports the challenge. The separate
`lake build --wfail Challenge` step checks the expected warnings at both
placeholders.

### Compare the two theorems

On Linux with bubblewrap installed and user namespaces enabled, run
the default comparison from the repository root.

```sh
lake comparator
```

Lake builds and exports the challenge and solution in a sandbox.
It compares the two statements and their defining dependencies,
checks the allowed axioms and runs Lean's kernel on the solution.

### Compare with six checkers

All results and timings below come from a verification trial. The
SHA-256 digests identify the files exported in that trial. Timings
exclude scheduling waits.

The pinned Lean 4.36.0 toolchain can run the comparison with all six
checkers in one command.

```sh
lake comparator --paranoid
```

In the trial, all six accepted the solution in 82 seconds. The comparison
covers the two existence theorems and their dependencies. To check the
rest of the library as well, use the whole-library procedure below.

### Repeat the comparison from exports

We also compared the same statements using Lean 4.37.1 on exports made
with Lean 4.36.0. Keep the [project toolchain](../lean-toolchain) pinned.
Use Bash in the same checkout after the build above. Install Lean 4.37.1
separately if needed.

```sh
elan toolchain install leanprover/lean4:v4.37.1
```

The two exports use the same list of declarations. It includes both
theorems, the allowed axioms and the built-in names the comparator
expects. Run the comparison from the repository root so it reads
[comparator.json](../comparator.json).

```bash
set -eu
exports=$(mktemp -d)
targets=(
  Quot Quot.mk Quot.lift Quot.ind
  NetworkCoding.exists_broadcast_network NetworkCoding.exists_two_pair_network
  propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
  optParam autoParam semiOutParam outParam
)
lake env leanexport Challenge -- "${targets[@]}" > "$exports/challenge.jsonl"
lake env leanexport NetworkCoding -- "${targets[@]}" > "$exports/solution.jsonl"
elan run leanprover/lean4:v4.37.1 lake comparator --paranoid \
  --challenge-from-export "$exports/challenge.jsonl" \
  --solution-from-export "$exports/solution.jsonl"
```

| Trial export | Seconds | SHA-256 |
| --- | ---: | --- |
| `challenge.jsonl` | 6 | `58167293f171a0a09778c34956ad7959e5bb2efaa6932feeadfd4a4bc6e08820` |
| `solution.jsonl` | 4 | `d41c345b42e726c8a3739f0f28e4c2b4d419feb3711fffa0609bd52644e7be5d` |

The trial comparison took 56 seconds. All six checkers accepted the
solution. The comparator printed `Your solution is okay!` and exited
with status zero.

## Replay the whole library and client

[NetworkCoding](../NetworkCoding.lean) and [Verify](../Verify.lean)
together import every library and client module. They exclude
`Challenge.lean` and its two proof placeholders.

In the trial, our resource monitor stopped `lake check --paranoid`
during Nanoda. We completed the check by exporting both default targets
together and running each of the six checkers separately on the same file.

### Export once with Lean 4.36.0

After building the project, run these commands from the root of a
checkout you trust. Allow about 2 GB for the export.

```sh
set -eu
exports=$(mktemp -d)
lake env leanexport NetworkCoding Verify > "$exports/library.jsonl"
sha256sum "$exports/library.jsonl"
```

`library.jsonl` · 1,896,791,385 bytes · SHA-256 `80d425bac056c45bf33cfbfcfe15a1cf63f13f097013241c7123093321b5a3a5`

The export took 52 seconds. The digest lets you check that all six
executables read the same file. The export alone does not establish
which commit produced it. To verify a particular revision, build that
revision and make your own export.

### Run the six checkers separately

Use the checker executables from Lean 4.37.1 for this step. Keep the
project and its export on Lean 4.36.0. Save the following as
`kernel.json` beside `library.jsonl`.

```json
{
  "use_stdin": false,
  "export_file_path": "library.jsonl",
  "permitted_axioms": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ],
  "unpermitted_axiom_hard_error": false,
  "num_threads": 4,
  "nat_extension": true,
  "string_extension": true
}
```

Run each command separately in a fresh Linux sandbox with networking
disabled. Give the checker read-only access to the two files and its
toolchain. Use the directory containing both files as the working
directory and put the Lean 4.37.1 binaries on the sandbox's `PATH`.

```sh
leanchecker-paranoid --from-export library.jsonl
lean4lean --import library.jsonl
nanoda_bin kernel.json
con-leche --jobs=4 library.jsonl
con-ron --jobs=4 library.jsonl
leanchecker --from-export library.jsonl
```

All six checkers accepted the trial export of the library and client
for typechecking.

| Checker | Seconds | Result |
| --- | ---: | --- |
| `leanchecker-paranoid` | 217 | accepted |
| `lean4lean` | 276 | accepted |
| `nanoda_bin` | 40 | accepted |
| `con-leche` | 26 | accepted |
| `con-ron` | 23 | accepted |
| `leanchecker` | 183 | accepted |

Record the executable name alongside each result. Both
`leanchecker-paranoid` and `leanchecker` print the label `Lean default`
in this version.

With `kernel.json`, Nanoda exited with status zero without printing a
completion line. We ran the same binary on the same export a second
time, changing only the setting that prints a success message. Nanoda
reported zero typechecker errors. Each run took 40 seconds.

Nanoda reports `Skipped exported but unpermitted axioms ["sorryAx"]`.
The export contains Lean's own declaration of `sorryAx`. The
[axiom audit](../Verify.lean#L195-L212) checks the transitive dependencies
of the imported `NetworkCoding` declarations, including generated ones.
None uses `sorryAx`.

## Verify the release timestamps

Use the release checkout containing `timestamps/`. Authenticate the
DigiCert and FreeTSA root certificates independently before trusting
the bundled PEM files. With GNU coreutils and OpenSSL, verify the
listed files and check each RFC 3161 reply against both the manifest
and the original query.

```sh
set -eu
sha256sum -c timestamps/manifest.txt
for name in digicert freetsa; do
  openssl ts -verify -CAfile "timestamps/$name.pem" -data timestamps/manifest.txt -in "timestamps/$name.tsr"
  openssl ts -verify -CAfile "timestamps/$name.pem" -queryfile timestamps/query.tsq -in "timestamps/$name.tsr"
done
```

The timestamps provide evidence that the digests in the manifest existed
by the time of each grant. Their scope is limited to the listed files.
The Lean checks establish the proof obligations separately.
