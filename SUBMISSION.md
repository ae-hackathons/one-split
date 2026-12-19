# One Split, How Many Ways?

## Description

Sort eight homes by five measurements. There are 35 places to draw a line, but only 33 different ways to split the homes. Why must two cuts repeat? And can we always avoid every other repeat?

We prove the exact number of choices a decision tree can have at its first split, for any number of examples and real features. The key is building each ordering from both ends so that groups of every size fit together. This resolves the equality conjecture posed by Leboeuf, LeBlanc and Marchand. Lean 4 checks the upper bound and a construction that reaches it. Try changing a measurement in the demo to see the count drop.

## Submission fields

- Team lead — Tiago de Gaspari
- Category — Machine learning theory or Other
- Tags — Decision trees, combinatorics, Lean 4
- [Interactive demo](https://ae-hackathons.github.io/one-split/)
- [GitHub project](https://github.com/ae-hackathons/one-split)
- [Presentation](https://ae-hackathons.github.io/one-split/talk.pdf) and [editable slides](https://ae-hackathons.github.io/one-split/talk.pptx)
- [Cover image](https://ae-hackathons.github.io/one-split/cover.png)
- [Full proof](https://ae-hackathons.github.io/one-split/paper.pdf) and [Lean theorem](https://github.com/ae-hackathons/one-split/blob/main/Literal.lean)
- [Original conjecture after Theorem 7](https://arxiv.org/pdf/2210.10781#page=10)

OpenAI Codex assisted with the proof, software, tests and presentation. The theorem concerns the number of possible partitions. Predictive accuracy is a separate question. Priority has not been independently established.

## Five-minute presentation

Start by sorting the homes by price. Move the cut and ask whether swapping the two groups makes a new split. Repeat the first feature to drop from 33 to 27. Reset, then explain why the first two and last two homes in a row have to fit the groups of three. Close with the proof idea and the role of Lean. [Speaker notes](TALK.md)
