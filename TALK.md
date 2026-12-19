# One Split, How Many Ways?

Five-minute talk. Open index.html and talk.pdf before presenting.

## 1. One Split, How Many Ways?

How many choices does a decision tree have when it asks its first question?

Tiago de Gaspari

Imagine sorting eight homes by price and choosing a cutoff. Now try sorting them by floor area. How many genuinely different groups can you make?

Leboeuf, LeBlanc and Marchand, Theorem 7, https://arxiv.org/pdf/2210.10781#page=10

Indexed.lean, Splits.exactColumns, and paper.pdf, Sections 1 to 4.

## 2. What counts as a different split?

A tree might ask, “Does this home cost less than $500,000?”

A cutoff puts cheaper homes on one side and the rest on the other. Swapping the names of the two groups gives the same split.

Price and floor area are features. Two features can put the very same homes together.

We count only splits with something on both sides. This tells us how many choices a single decision has before we train a tree.

Leboeuf, LeBlanc and Marchand, Theorem 7, https://arxiv.org/pdf/2210.10781#page=10

Indexed.lean, Splits.exactColumns, and paper.pdf, Sections 1 to 4.

## 3. Five features give 35 places to cut

Only 33 can give different splits.

Each digit names a home. Each row sorts all eight homes by one feature. Seven gaps per row give 35 cuts.

The dark group shows one cut. Move it across the rows to try the others.

Open the demo at its default settings. The first row begins with homes 1, 7 and 6. The gap after 6 puts those three together.

Leboeuf, LeBlanc and Marchand, Theorem 7, https://arxiv.org/pdf/2210.10781#page=10

Indexed.lean, Splits.exactColumns, and paper.pdf, Sections 1 to 4.

Demo screenshot from index.html. The example orders appear in experiment.txt.

## 4. Why do some cuts repeat?

Only eight homes can stand alone.

Each row has two ends, so the five rows try to isolate a home ten times. At least two cuts must repeat.

Here we copied the first row over the last. That leaves only 27 different splits.

Click Repeat first feature. Point out that a repeated ordering adds nothing. Reset to restore 33. This is an example of a poor arrangement, not the best four-feature result.

Leboeuf, LeBlanc and Marchand, Theorem 7, https://arxiv.org/pdf/2210.10781#page=10

Indexed.lean, Splits.exactColumns, and paper.pdf, Sections 1 to 4.

Demo screenshot after copying the first order.

## 5. The challenge is to make every size work

A row that starts with 1, 7, 6 must keep its earlier choices.

The first home belongs to the first pair. That pair belongs to the first triple. The same rule applies from the other end.

Earlier work counted the most groups possible at each size. Could one set of rows reach every limit at once?

Build a row from both ends. The two growing groups cannot use the same home. Choosing great pairs and great triples separately could violate that rule.

Leboeuf, LeBlanc and Marchand, Theorem 7, https://arxiv.org/pdf/2210.10781#page=10

Indexed.lean, Splits.exactColumns, and paper.pdf, Sections 1 to 4.

## 6. The proof builds each row from both ends

Join a group to a larger group that adds one home.

We use a matching, a way to pair positions without using one twice. A position can pass a growing group along or stay unused.

In the middle, pair groups that share no homes. Read one chain forward and the other backward to get a feature order.

For an odd number of homes a single unused home goes in the middle. The graph pairs two copies of each unused position together. A used position instead has a way in and a way out.

Leboeuf, LeBlanc and Marchand, Theorem 7, https://arxiv.org/pdf/2210.10781#page=10

Indexed.lean, Splits.exactColumns, and paper.pdf, Sections 1 to 4.

## 7. Why can we always find the pairs?

Any odd number of positions needs at least one partner outside.

We give each position one unit of weight to share among possible partners. We prove every odd group sends at least one unit outside.

The key is symmetry. Swapping two home names preserves all weights. A matching theorem then guarantees the pairs.

Take the smallest odd group with minimum outgoing weight. A swap either preserves it or takes it completely away. In the second case every group member distinguishes the two swapped homes. This lets us color the positions so internal edges cross colors. An odd color imbalance forces weight out. The paper handles the all-or-none middle case.

Leboeuf, LeBlanc and Marchand, Theorem 7, https://arxiv.org/pdf/2210.10781#page=10

Indexed.lean, Splits.exactColumns, and paper.pdf, Sections 1 to 4.

## 8. The exact limit for one question

Lean verified that every group size can reach its limit together.

For groups of a given size, take the smaller of two counts. One is twice the feature count. The other is how many groups of that size exist.

Add the counts for all nonempty, proper sizes and divide by two. Each split has two sides.

The formula works for arbitrary real measurements. It gives a maximum over possible data sets. It does not say a split predicts well. The conjecture appears after Theorem 7 of the cited paper. Priority needs independent review.

Leboeuf, LeBlanc and Marchand, Theorem 7, https://arxiv.org/pdf/2210.10781#page=10

Indexed.lean, Splits.exactColumns, and paper.pdf, Sections 1 to 4.

## Formal proof in Lean 4

[Slides 9–12](talk.pdf#page=9) explain the proof and show the Lean code for the main steps. The appendix speaker notes contain the full source. The [Lean project](lean-proof.zip) includes the source files, build instructions and verification log. The same ZIP is attached to the PDF.

### 9. The exact number of splits

For m distinct rows and d real features, each group of size i must come from the low or high end of a feature. At most 2d groups can occur, and there are only C(m,i) possible groups of that size.

The theorem maximizes over data sets. Ties within a column are allowed. The next slides continue this same declaration.

### 10. One row gives no split

A split needs two nonempty groups. With one row, both the set of splits and the sum in the formula are empty. The proof supplies a data set and checks the upper bound for every other one.

The agreement lemma counts an unordered pair once by identifying the side that contains a fixed row.

### 11. One set of orders reaches every bound

A perfect matching joins nested groups and pairs disjoint ends. Reading each pair from opposite ends gives one feature order. The lemma attained supplies a data set that meets every size bound together.

The matching uses a weighted graph. Every odd vertex set sends at least one unit of weight outside. Deleting s vertices can therefore leave at most s odd components, giving the perfect matching criterion.

### 12. The construction attains the maximum

The first part of exactPairs gives a data set attaining the bound. Its second part bounds every data set. Doubling both counts gives the stated equality with no division or rounding.

This closes the preceding theorem. The appendix notes contain the matching proof and all the Lean modules that connect it to real thresholds.
