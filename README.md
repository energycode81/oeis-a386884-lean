# A closed formula for OEIS A386884, proved in Lean 4

Jeff Echt, December 2026

[![Check the Lean proof](https://github.com/energycode81/oeis-a386884-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/energycode81/oeis-a386884-lean/actions/workflows/lean.yml)

[A386884](https://oeis.org/A386884) counts the sets of four different strict cuboids that fill
an n × n × n cube. A cuboid is a rectangular box, and it is strict when its three side lengths
are all different. Two cuboids count as the same when they have the same three side lengths,
wherever they sit and however they are turned. The OEIS entry lists 49 terms and no formula.

## The theorem

Write a(n) for the n-th term of A386884. For every n ≥ 5, compute a(n) in three steps:

1. Let m = n − 4.
2. Let k be m/2, rounded up to the next whole number when m is odd.
3. Then a(n) = m · k · (k + 1) / 2.

For n ≤ 4 there are no such fillings, so a(n) = 0.

Examples:

| n | m = n − 4 | k = m/2 rounded up | a(n) = m · k · (k + 1) / 2 |
|---|---|---|---|
| 5 | 1 | 1 | 1 · 1 · 2 / 2 = 1 |
| 6 | 2 | 1 | 2 · 1 · 2 / 2 = 2 |
| 7 | 3 | 2 | 3 · 2 · 3 / 2 = 9 |
| 8 | 4 | 2 | 4 · 2 · 3 / 2 = 12 |

The same formula in standard notation is

    a(n) = (n − 4) · T(⌈(n − 4)/2⌉)

Here the brackets ⌈ ⌉ are the "ceiling" brackets: ⌈x⌉ means x rounded up to the nearest whole
number, so ⌈3/2⌉ = 2 and ⌈4/2⌉ = 2. T(k) is the k-th triangular number,
T(k) = 1 + 2 + ... + k = k(k + 1)/2, so T(1) = 1, T(2) = 3, T(3) = 6. The letter k is just the
name of the number that T is applied to; in the formula that number is ⌈(n − 4)/2⌉.

In Lean the theorem is `A386884.strictCount_eq` in `Main.lean`, where T is called `tri`.

## Relation to A178312

The formula itself is not new. It is the formula of
[A178312](https://oeis.org/A178312), shifted by 4 places: for every n ≥ 4,

    A386884(n) = A178312(n − 4)

For example, A386884(7) = A178312(3) = 9. This is how the formula was found: a computer
comparison of the terms listed in OEIS showed that the two sequences agree. As of
December 2026, neither OEIS entry mentions the other. What is proved here is that the
agreement holds for every n ≥ 4, not only for the listed terms.

## Status: fully machine-checked

The whole proof is checked by Lean 4 with Mathlib. Nothing is assumed:

* **No `sorry`.** In Lean, `sorry` marks a step that is left unproved. There is none anywhere in
  this project, so every step, including the claim that no other way of cutting the cube exists,
  is proved.
* **Only the standard axioms.** The file `Main.lean` ends with `#print axioms`, and the build
  prints

      'A386884.strictCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound]

  These are the three axioms that Lean's own library and essentially all of Mathlib rest on.
  No extra axiom was added for this proof.
* **Checked against the OEIS data.** `formula_matches_oeis` confirms that the formula gives all
  49 terms listed in the OEIS entry.

GitHub also repeats the check automatically. After every change to this repository, the
workflow "Check the Lean proof" installs Lean, downloads Mathlib and rebuilds the whole proof
from scratch on GitHub's servers. The badge at the top of this page is green when the latest
run passed, and the full build log, including the axioms line above, is under the
[Actions tab](https://github.com/energycode81/oeis-a386884-lean/actions).

Anyone can also repeat the check on their own machine with the two commands under "Build" below.

## What exactly is proved

The cube is made of n × n × n unit cells. Each cell is named by three whole numbers (x, y, z),
each from 0 to n − 1.

The Lean code needs two words where the OEIS entry has one. A *box* is a cuboid placed at a
particular position in the cube, and its *shape* is its three side lengths.

* A box is given by six whole numbers x0 < x1, y0 < y1, z0 < z1, all between 0 and n. It
  consists of the cells (x, y, z) with x0 ≤ x < x1, y0 ≤ y < y1 and z0 ≤ z < z1. Its side
  lengths are x1 − x0, y1 − y0 and z1 − z0.

  The lower end of each range is included and the upper end is not. That way a box from 0 to 3
  and a box from 3 to 7 sit side by side without sharing a cell, and the length of a side is
  simply the difference of its two ends. Mathematicians write such a range as `[x0, x1)`: the
  square bracket means "this end is included" and the round parenthesis means "this end is
  not". The mixed brackets are deliberate, not a typo.
* A box is strict when its three side lengths are all different. A strict cuboid in the OEIS
  entry is a strict box here.
* A filling is four boxes such that every cell of the cube lies in exactly one of them.
* The shape of a box is its three side lengths, sorted from smallest to largest.
* `strictCount n` is the number of sets of four different shapes for which some filling exists
  whose four boxes are all strict and have exactly those four shapes. In the words of the OEIS
  entry, it is the number of sets of four different strict cuboids that fill the cube. This is
  a(n).

## Files

| File | Content |
|---|---|
| `Count.lean` | The two-slab families `fam n a p q` (one cut into two slabs, then one cut in each slab) and the count of them: `ncard_Pat`. |
| `Geometry.lean` | `two_slab`: every filling by four strict cuboids of different shapes is a two-slab filling. |
| `Main.lean` | The definition `strictCount`, the main theorem `strictCount_eq`, and `formula_matches_oeis` (the formula gives the 49 listed terms). |

## Why it is true, in brief

1. A strict box can contain at most two corner cells of the cube, and then only two that are
   joined by an edge of the cube. Name each corner by three digits, 0 for the low end and 1 for
   the high end of each direction. No two of the corners 000, 110, 101, 011 are joined by an
   edge, so they lie in four different boxes, and so do the other four corners. Hence each box spans exactly one edge of the cube,
   and the four edges match up the eight corners. There are nine such matchings, of two kinds up
   to renaming the axes; in both kinds a few cells force the boxes into the two-slab pattern.
2. A two-slab family is given by three cuts (a, p, q). After removing the symmetries
   (flip a slab, swap the slabs, read a 2 × 2 grid the other way) each family has exactly one
   canonical triple, and the canonical triples are counted directly.

## How this proof was written

The formula and the Lean proof were developed with Claude Fable 5.2, an AI model made by Anthropic,
working at the author's direction. The Lean code was written by Claude.

The correctness of the result does not depend on trusting an AI. Lean checks every step of the
proof independently, and anyone can rerun that check. What a human reader should review is
that the definitions in `Main.lean` (box, filling, shape, `strictCount`) say what the OEIS
entry means; the section "What exactly is proved" describes them in plain terms.

## Build

You need [Lean 4](https://lean-lang.org/install/) (installed through `elan`). From this folder:

    lake exe cache get
    lake build

The first command downloads a prebuilt copy of Mathlib, so that it does not have to be compiled
on your machine. The second checks the proof. It ends with "Build completed successfully" and
prints the axioms that the main theorem depends on.

The Lean version is fixed in `lean-toolchain` and the Mathlib version in `lake-manifest.json`.
