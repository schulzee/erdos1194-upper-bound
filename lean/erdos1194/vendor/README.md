# vendor — third-party Lean files

The files in this directory are unchanged copies of files of another project. They keep their original
licence headers and author lines. Do not edit them. Our rule "no personal names in Lean files" is for
our own files (`Erdos1194/`); it does not apply here, because the licence requires the attribution.

| file here | source path | lines | sha256 (first 16 hex digits) |
|---|---|---|---|
| `ErdosProblems/Erdos207/FiniteProbability.lean` | `src/latest/ErdosProblems/Erdos207/FiniteProbability.lean` | 648 | `f5cc0356f65bb7b5` |
| `ErdosProblems/Erdos207/FiniteRealExpectation.lean` | `src/latest/ErdosProblems/Erdos207/FiniteRealExpectation.lean` | 202 | `0483bfc16c26a5a8` |

- Source repository: https://github.com/plby/lean-proofs
- Commit: `8822f7ddef30fadbd92e1c6ab4ed897af356af5e` (commit date 2026-09-15); the copies were taken from the git
  objects of a local clone on 2026-11-29 (`git show <commit>:<path>`), byte for byte.
- Licence: Apache License, Version 2.0. Each file has the header "Released under Apache 2.0 license as
  described in the file LICENSE" with its copyright and author lines. `LICENSE.upstream` is the file
  `src/latest/LICENSE` of the source repository (it says that some files of the repository are under
  Apache 2.0). `LICENSE-APACHE-2.0` is the full text of the licence.
- Changes: none. The module names are the original ones (`ErdosProblems.Erdos207.FiniteProbability`,
  `ErdosProblems.Erdos207.FiniteRealExpectation`; namespace `Erdos207`). The upstream toolchain is Lean 4.33.0;
  the files compile unchanged with Lean 4.33.1 and our pinned Mathlib.
- Use in this project: the finite probability framework (`FiniteLaw`, `independentBits`, `probability`,
  `expectationReal`, union bound, Markov inequality). (The list of the declarations that we use is in internal working notes, not included.)
- `build.sh` compiles these files from this directory (`vendor:` lines of `modules.txt`). The build does not
  need the reference clone any more.
