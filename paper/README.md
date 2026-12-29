# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation script for the Woryna prefix-code proportion manuscript. | Sections 1, 3, 4, 7 | 1 s |
| `paper/figures/make_discovery_architecture.py` | Generate the Section 1 Discovery and Proof Architecture figure (300 DPI). | not named in the text | 2 s |
| `paper/figures/make_hero.py` | Generate the page-1 wide hero banner (300 DPI, 1:1 print scale). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, numpy.

A folder that the paper names is here inside `paper/`: `figures/` is `paper/figures/`.

The paper also names files that are not here. Not complete, or not here at all: `figures/`.

These files belong to the edition 2026-12-29-v10 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `c4c6bb2ebb6f6842d4198e05238ef2dddbf82de5c3fac684a811ee25a89485f6`; of this copy: `0468889c2b518f16cb576171f5e819384e5bbd58dc91aa938562905af7b2cb8f`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
