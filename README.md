# Continuous monotone selections and dimension zero

For a space `X` let `F(X)` be the family of its nonempty closed subsets with the Vietoris topology. A
*continuous selection* for `F(X)` chooses from every `S` in `F(X)` a point of `S` that depends
continuously on `S`. V. Gutev and T. Nogura ask in *Selection problems for hyperspaces* (Open Problems in
Topology II, Chapter 17, Question 15; also Problem 5.10 of Repovš and Semenov in Recent Progress in
General Topology II):

> Is there a completely metrizable space `X` with a base of clopen sets, with `dim X ≠ 0`, and with a
> continuous selection for `F(X)`?

This repository answers the question for **monotone** selections, that is, for selections with
`f(S) = f(T)` whenever `S ⊆ T` and `f(T) ∈ S`: there is no such space.
The answer to the full question is yes: see [closed-set-selection-positive-dimension](https://github.com/m5991/closed-set-selection-positive-dimension)
(30 December 2026). The selection there is not monotone, and by the theorem here it cannot be.

**What is proved**

* **Theorem.** For a nonempty metrizable space `X` the following are equivalent:
  1. `X` has a base of clopen sets and a linear order with open rays in which every nonempty closed set
     has a least element (`X` is *Sorgenfrey well-orderable*);
  2. `X` has a base of clopen sets, and `F(X)` has a continuous monotone selection;
  3. `X` is completely metrizable and `dim X = 0`;
  4. `X` is homeomorphic to a closed subspace of `D^ℕ` for some discrete space `D`.

  The new part is that 1 and 2 imply `dim X = 0`. The other parts are known.
* **Two questions are one.** Question 9 of the same chapter (Problem 388 in the numbering of the book)
  asks whether every space with a continuous selection for `F(X)` is Sorgenfrey well-orderable. By the
  theorem, and by a theorem of van Mill, Pelant and Pol on completeness, Question 9 and Question 15 are
  equivalent for metrizable spaces with a base of clopen sets: all such spaces with a continuous selection
  for `F(X)` are Sorgenfrey well-orderable if and only if all of them satisfy `dim X = 0`.
  Neither holds: see [closed-set-selection-positive-dimension](https://github.com/m5991/closed-set-selection-positive-dimension).
  For general spaces Question 9 was already answered with no; the credits are on that page.

**How.** Fix an open cover and call a set good if it has a partition into small relatively open pieces.
The main step shows that an initial segment without greatest element is good if all its proper closed
initial segments are good. For this a step function `H` moves every point `e` beyond the largest ball
around `e` that is still bounded. The smallest set that contains the least element and is closed under `H`
and under suprema is closed and discrete. It cuts the initial segment into open intervals, and its points
get small clopen neighbourhoods, which exist because the space has a base of clopen sets.

## Files

* [`PROOF.md`](PROOF.md): the complete written proof.
* [`MonotoneSelections.lean`](MonotoneSelections.lean): the same proof in Lean 4 with Mathlib 4.36.0. The
  main statements are `main_theorem`, `stronglyZeroDimensional_of_monotoneSelection` and
  `problem_388_iff_question_15`. There is no `sorry` and no `native_decide`, and only the three standard
  axioms are used (`propext`, `Classical.choice`, `Quot.sound`).
* `check/run.sh`: compiles the file and checks it with Lean's own kernel and with nanoda, an independent
  kernel written in Rust. The output of one run is in `check/results.txt`.
* `check/definitions.py`: compares the four copied definitions with the current file of Formal
  Conjectures.

```
./check/run.sh                 # needs elan, git and about 7 GB of disk for the compiled Mathlib
python3 check/definitions.py
```

## What is assumed, and what was not checked

* The Lean statements use Mathlib's Vietoris topology, `ZeroDimensionalSpace` for "base of clopen sets"
  and `TopologicalSpace.IsCompletelyMetrizableSpace`. "Strongly zero-dimensional" is stated as: every two
  disjoint closed sets are separated by a clopen set. For metrizable spaces this is covering dimension
  zero. The Lean theorem `stronglyZeroDimensional_iff_cover` shows that it is the same as: every open
  cover has a refinement that is a partition into clopen sets.
* The theorem of van Mill, Pelant and Pol (a metrizable space with a continuous selection for `F(X)` is
  completely metrizable) is quoted. It is needed only to connect the two questions, not for the theorem.
  For monotone selections we prove completeness directly. The remarks in Sections 5 and 6 of the proof are
  not in the Lean file either.
* We searched the literature (the surveys of Gutev and of Repovš and Semenov, zbMATH, arXiv, papers that
  cite the sources of the question) and the public collections of machine-made proofs, including their
  issues and pull requests, on 30 December 2026. We found no earlier proof that 1 or 2 implies `dim X =
  0`. This is not a proof that there is none. The closest paper that we found is V. Gutev and T. Nogura,
  *Set-maximal selections*, Topology Appl. 157 (2010), 53–61; Section 6 of the proof compares it with the
  theorem. We could not read some other papers of the same authors.

## Earlier work used or compared

* Monotone selections are the selections of least elements for suitable orders: E. Michael (1951); V.
  Gutev and T. Nogura (2001); see Section 2 of Gutev,
  [arXiv:2606.01431v3](https://arxiv.org/abs/2606.01431v3).
* 3 implies 1: R. Engelking, R. W. Heath and E. Michael (1968); see also M. M. Choban (1970).
* Special cases of the new part: suborderable spaces (H. Herrlich 1965, S. Purisch 1977), scattered spaces
  (R. Telgársky 1968), locally compact spaces (V. Gutev 2008).
* For selections on pairs of points the answer is different: a metrizable space with a base of clopen
  sets, `dim X > 0` and a linear order with open rays is in the public collection
  [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/weak-selections-metrizable)
  (27 December 2026). Its authors remark that the question for `F(X)` stays open; it is
  answered in [closed-set-selection-positive-dimension](https://github.com/m5991/closed-set-selection-positive-dimension).

## How this was made

AI agents (Claude, by Anthropic) found and wrote these proofs, wrote the Lean file and wrote this text, on
30 December 2026. Another AI agent that saw nothing but the statements and the proof searched it for an
error. It found the proof correct and asked for more detail in some places, which was added. An AI model of
another company then checked the proof, the Lean statements and the comparison with earlier work, and
found no error. No human
mathematician has taken part yet. Corrections and references to earlier work are welcome.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).
