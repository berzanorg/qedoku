# Qedoku

The fastest formally verified 9x9 Sudoku solver.

![Qedoku, the fastest formally verified 9x9 Sudoku solver](banner.png)

Written in Zig with no heap allocations and 128-bit SIMD bitboards. Lean 4 proves the algorithm is
sound, complete, terminates, and checks uniqueness. SAW and Cryptol (with Bitwuzla) prove the
compiled LLVM bitcode matches the reference specs. Alive2 checks that LLVM's `-OReleaseFast`
optimizations preserve the leaf kernels.

## Benchmarks

Throughput in puzzles/s (higher is better), `ReleaseFast`, `limit = 2`, `max = 2000`, on the six
standard `tdoku` suites.

### Apple M5 (`aarch64-darwin`, NEON)

| Solver | kaggle | 17_clue | serg | magictour | hard1905 | hard1106 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **qedoku** | **4.30M/s** | **945k/s** | **1.16M/s** | **248k/s** | **37.6k/s** | **25.1k/s** |
| jsolve | 779k/s | 393k/s | 505k/s | 88.4k/s | 12.0k/s | 7.56k/s |
| fsss | 560k/s | 421k/s | 547k/s | 89.8k/s | 11.2k/s | 7.44k/s |
| kudoku | 155k/s | 73.0k/s | 190k/s | 17.7k/s | 4.19k/s | 2.04k/s |

`tdoku` and `fsss2` use x86 SIMD intrinsics and do not build on ARM64.

### AMD Ryzen 9 9955HX (`x86_64-linux-gnu`, Zen 5, `-Dcpu=x86_64_v3`)

| Solver | kaggle | 17_clue | serg | magictour | hard1905 | hard1106 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **qedoku** | **2.22M/s** | **638k/s** | **777k/s** | **180k/s** | **27.9k/s** | **18.9k/s** |
| tdoku | 1.17M/s | 391k/s | 568k/s | 127k/s | 22.5k/s | 14.1k/s |
| fsss2 | 1.62M/s | 394k/s | 336k/s | 63.3k/s | 10.1k/s | 5.62k/s |
| jsolve | 569k/s | 300k/s | 374k/s | 67.2k/s | 9.14k/s | 5.74k/s |
| fsss | 413k/s | 311k/s | 382k/s | 65.8k/s | 8.23k/s | 5.38k/s |
| kudoku | 119k/s | 59.9k/s | 150k/s | 15.1k/s | 3.56k/s | 1.72k/s |

### AMD Ryzen 5 3500U (`x86_64-linux-musl`, Zen+, `-Dcpu=x86_64_v3`)

| Solver | kaggle | 17_clue | serg | magictour | hard1905 | hard1106 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **qedoku** | **961k/s** | **225k/s** | **256k/s** | **66.2k/s** | 10.3k/s | **6.83k/s** |
| tdoku | 497k/s | 172k/s | 237k/s | 58.8k/s | **10.6k/s** | 6.56k/s |
| fsss2 | 700k/s | 150k/s | 115k/s | 24.0k/s | 3.84k/s | 2.09k/s |
| jsolve | 232k/s | 103k/s | 114k/s | 25.1k/s | 3.46k/s | 2.15k/s |
| fsss | 170k/s | 93.2k/s | 103k/s | 21.1k/s | 2.67k/s | 1.70k/s |
| kudoku | 40.5k/s | 20.0k/s | 44.5k/s | 5.21k/s | 1.26k/s | 601/s |

Run locally with `zig build bench -Dcompare=true`.

## Verification

```text
Lean 4 (10 submodules, 0 sorry, 0 axioms)
  Proves soundness, completeness, uniqueness, and termination.
     │
     │  same specs (reviewed + tested)
     ▼
SAW + Cryptol + Bitwuzla (58 LLVM proofs + popcount32)
  Proves unoptimized LLVM IR matches the Cryptol specs.
     │
     │  LLVM -OReleaseFast
     ▼
Alive2 (14/14 leaf kernels)
  Checks that LLVM optimizations preserve kernel behavior.
```

- **Lean 4** (`lean/Qedoku/*.lean`): proves `solve_sound`, `solve_complete`,
  `solve_zero_iff_unsolvable`, `solve_unique_iff`, and `solve_unique_solution` over the bitboard
  model with `progressMeasure` termination.
- **SAW + Cryptol** (`saw/Qedoku.cry`, `saw/verify.saw`): proves 58 LLVM bitcode specs and
  `popcount32` equivalence (validators, `initState`, propagation steps, branching helpers,
  `extractSolution`).
- **Alive2** (`src/kernels.zig`): validates all 14 leaf kernels with `alive-tv` (0 incorrect, 0
  timeouts).

### Trusted Computing Base

- SAW verifies 58 bounded functions, not the unbounded loops (`propagateState`, `solve`) or
  heuristic wrappers (`initFrameWeighted`, `initFrameOrPair`), which compose those verified steps.
- Lean 4 and Cryptol specs are matched by review and unit tests, not an automated translator.
- `alive-tv` checks `src/kernels.zig` with `--disable-undef-input --disable-poison-input
  --src-unroll=9 --tgt-unroll=9`.
- Lean 4, SAW/Cryptol/Bitwuzla, Alive2/Z3, Zig's IR lowering, and LLVM's backend are in the TCB.

## Design

A 9x9 board is split into three 27-cell horizontal bands (`band = cell / 27`, `bit = cell % 27`).
Each bitboard is a 128-bit SIMD vector (`@Vector(4, u32)`): lanes 0..2 hold one band each, and lane
3 is zero.

```text
State (160 B, align(16)) — 10 SIMD vectors

  candidates[0..8]   lane 0: cells  0..26 (band 0)
  assigned           lane 1: cells 27..53 (band 1)
                     lane 2: cells 54..80 (band 2)
                     lane 3: 0
```

`State` holds 9 candidate bitboards (digits `1..9`) and one `assigned` bitboard. All 10 vectors stay
in SIMD registers during propagation, with no heap allocations. Search uses a fixed `[82]Frame`
stack (`176 B` each) and overwrites the parent frame in place on its last branch.

**Propagation** (`propagateState`) loops until a fixpoint or contradiction:

- **Naked singles**: computes `one` (≥1 candidate) and `two` (≥2 candidates) across all 9 digits via
  a pairwise tree reduction. Missing bits in `one` are contradictions; unassigned bits in
  `one & ~two` are assigned immediately.
- **Hidden singles**: scans digits in a 9-bit dirty mask for rows, columns, or boxes with one
  candidate left. Cross-band columns use two cyclic SIMD shuffles (`otherBands`).
- **Box-line (locked candidates)**: eliminates a dirty digit from a row or column when confined to
  one box (and vice versa). Skipped on dense roots (`> 29` clues) and endgame branches (`< 32`
  unassigned cells).

**Branching** picks a cell with the fewest candidates (preferring 2-candidate bivalue cells):

- **Dense puzzles** (`> 29` clues) pick the first bivalue cell directly (`initFrameFast`).
- **Sparse puzzles** (`<= 29` clues) score up to 3 bivalue cells per band by naked-single triggers
  on peers sharing a candidate (`scoreBivaluePeers`) plus a 72-byte house/digit conflict table
  (`ConflictWeights`). On sparse states (`<= 29` assigned), shared bivalue peers also trigger
  naked-pair elimination (`applyNakedPair`).

Once all 81 cells are assigned, `extractSolution` decodes each band into digits `1..9` with vector
byte shuffles (`@shuffle`), without division or modulo.

## Usage

Enter the Nix dev shell (Zig 0.17.1, Lean 4.35.0, SAW 1.5, LLVM 21, Alive2, Bitwuzla, Z3,
`treefmt`):

```sh
nix develop
```

Build and solve puzzles from CLI arguments or stdin (one 81-char `.`/`0`/`1`–`9` line per puzzle;
blank lines and `#` comments are skipped):

```sh
zig build -Doptimize=ReleaseFast
zig build run -- "8..........36......7..9.2...5...7.......457.....1...3...1....68..85...1..9....4.."
```

### C ABI

`src/root.zig` exports a zero-allocation C ABI alongside the Zig module:

```c
// Grids store 0 for empty cells and 1..9 for digits.
// Writes the first solution to `out` and returns the number of solutions found up to `limit`
// (0 = unsolvable, 1 = unique when limit = 2, 2 = multiple solutions).
uint8_t qedoku_solve(const uint8_t puzzle[81], uint8_t limit, uint8_t out[81]);
bool qedoku_is_valid_solution(const uint8_t puzzle[81], const uint8_t solution[81]);
```

### Commands

| Command | Purpose |
| :--- | :--- |
| `nix develop` | Enter the pinned toolchain shell |
| `zig build` | Build the `qedoku` library and CLI |
| `zig build run` | Run the streaming CLI solver (pass puzzles as arguments or via stdin) |
| `zig build test` | Run Zig unit tests for the library and CLI |
| `zig build validate` | Check LLVM `-OReleaseFast` optimizations on all 14 leaf kernels with Alive2 |
| `zig build verify` | Verify 58 LLVM bitcode specs and `popcount32` with SAW and Bitwuzla |
| `lake -d lean build` | Check all 10 Lean 4 proof submodules |
| `treefmt --ci` | Check formatting for Nix, Markdown, TOML, and Zig files |
| `nix flake check` | Run the Nix flake formatting check |
| `zig build bench -Dcompare=true` | Benchmark `qedoku` against `tdoku`, `fsss2`, `jsolve`, `fsss`, and `kudoku` |

## Layout

```text
src/
  kernels.zig     Alive2-validated SIMD kernels and validators
  state.zig       Peer masks, clue loading, assignment, extraction
  propagate.zig   Register-resident propagation loop and steps
  search.zig      Bivalue scoring, naked pairs, stack-only solver
  root.zig        Public Zig module and C ABI exports (qedoku_*)
  main.zig        Zero-allocation streaming CLI
saw/
  Qedoku.cry      Cryptol reference specifications
  verify.saw      58 LLVM bitcode proofs + popcount32 equivalence
lean/
  Qedoku.lean     Top-level Lean 4 entry point
  Qedoku/*.lean   10 proof submodules (Validate through Solve)
bench/
  bench.zig       Multi-solver throughput benchmark harness
```
