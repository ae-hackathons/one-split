# One Split, How Many Ways?

> **Indago · Local Lean check**
>
> Indago’s local Lean checker passed 133 theorem declarations in 11 modules. The hosted paper review has not run.
>
> [Local verification record](INDAGO.md) · [Indago checker](https://github.com/ae-hackathons/indago/blob/5411ece1c63b38e4ed3aba070a323145e93eec06/backend/proofaudit/checks/lean/Check.lean)

**Formal proof in Lean 4**

[Slides 9–12](talk.pdf#page=9) explain the proof and show the Lean code for the main steps. The appendix speaker notes contain the full source. The [Lean project](lean-proof.zip) includes the source files, build instructions and verification log. The same ZIP is attached to the PDF.

[Live demo](https://ae-hackathons.github.io/one-split/) · [Research paper](https://ae-hackathons.github.io/one-split/paper.pdf) · [Formal theorem](Literal.lean) · [Slides](https://ae-hackathons.github.io/one-split/talk.pdf) · [Speaker notes](TALK.md)

![Interactive example](cover.png)

Five measurements of eight homes give 35 places to cut. Only 33 splits can be different. Try the orderings that reach 33, then repeat a measurement to see the count fall. Our Lean proof gives the exact maximum for every sample size and feature budget, resolving the equality conjecture after Theorem 7 in the cited paper.

## Try it

Extract the folder and open index.html in a browser. No server, account or installation is needed. Start with eight examples and five features. Move the cut, then repeat the first feature. The counter drops from 33 to 27. Reset and change the number of features. The browser recomputes counts directly from the orders.

## What the proof establishes

For m ≥ 2 examples and d real features, the maximum is half the sum, over i from 1 to m−1, of min(2d, binomial(m,i)). A split uses a single feature threshold, both sides must be nonempty, and exchanging sides changes nothing. For a single example the empty sum is trivially zero.

[Splits.stump_exact](Stumps.lean) permits ties and a budget of at most d columns. [Splits.exactColumns](Indexed.lean) gives exactly d columns with every column injective. The count represents each unordered partition by its side containing a distinguished example. The proof maximizes capacity over possible data sets. It gives no accuracy guarantee.

The main construction chooses nested subsets at both ends of each feature. [Marriage](Marriage.lean) and [Fractional](Fractional.lean) prove the matching criterion and odd-boundary lemmas. [Layers](Layers.lean), [Symmetry](Symmetry.lean) and [Cube](Cube.lean) verify the weighted graph. [Paths](Paths.lean), [Down](Down.lean) and [Chains](Chains.lean) recover the paired orders.

[Splits.Audit.twiceExact](Literal.lean) states the result using actual unordered pairs of groups cut by a threshold on a real measurement. It covers distinct rows, permits ties in a given feature and proves twice the count to avoid rounding. This includes the one-row case.

The conjecture appeared in [NeurIPS 2020](https://proceedings.neurips.cc/paper_files/paper/2020/file/d2a10b0bd670e442b1d3caa3fbf9e695-Paper.pdf#page=5). The expanded treatment is [Leboeuf, LeBlanc and Marchand, Theorem 7 and the conjecture below it](https://arxiv.org/pdf/2210.10781#page=10). Research priority and the match to the published definitions warrant independent review.

## Reproduce the checks

Run these commands inside the extracted directory with Python 3.10+ and Lean 4.19.0 via elan and Lake. The first online setup requires network access for mathlib and its cache.

```sh
python3 test.py
sh verify.sh
```

The verifier checks every module from source in a fresh temporary directory. For an existing compatible mathlib installation, use OFFLINE=1 with LEAN_PATH pointing to mathlib and its dependencies. This is how the included [log](lean.txt) was produced. Main results use only propext, Classical.choice and Quot.sound. The proof does not depend on the demo or Python.

The tests independently count partitions for 137 combinations of sample size 2 through 9 and feature budgets through saturation. To rebuild the witnesses, install NetworkX (tested with 2.8.8) and run python3 generate.py. A different valid matching may change the displayed rows. The matching generator is outside the formal proof.

## Publication files

The demo runs directly from the repository root on GitHub Pages. The [submission copy](SUBMISSION.md) includes the demo walkthrough. [PowerPoint](talk.pptx) includes presenter notes. To rebuild the paper, run pdflatex paper.tex twice. Source and verification files are included for review. No license is presumed.

Tiago de Gaspari. OpenAI Codex assisted with research, proof development, implementation, tests and communication.
