# Two equally likely candidates beat metric distortion 3

[Paper](paper.pdf) · [Lean statements](CoinChallenge.lean) · [Lean proof](Coin)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Problem** ([Cai, Gao, Ramakrishnan and Wang, 2026](https://arxiv.org/abs/2602.08871), Concluding Thoughts): voters and candidates are points in a metric space that we don't see. We only see how each voter ranks the candidates, closer ones first. We want a candidate whose average distance to the voters is not much larger than the smallest possible. Choosing one candidate by a fixed rule cannot guarantee less than 3 times the smallest average distance. Is it enough to choose two candidates and flip a fair coin? They conjecture that it is.

**Answer:** yes. There is a constant ε > 0 such that in every election some two candidates, possibly equal, have average cost at most 3 − ε times the smallest possible, for every metric that fits the rankings.

## Details

- **Lower bound:** a fair coin between two candidates cannot guarantee less than 8/3.
- **What it does not say:** the proof gives only the tiny value ε = 2⁻¹⁸⁶. The best constant is open. A good pair can be found by solving many linear programs, but we know no simple rule that finds it.
- **Known before:** as far as we know, [Seddighin and Seddighin](https://arxiv.org/abs/2611.39974) were the first to get below 3 with two candidates. Their two probabilities may differ, and they left the fair coin open. Our proof builds on several of their ideas. [Jia and Peng](https://arxiv.org/abs/2608.26854) proved it for a list of 164 equally likely candidates, counted with repetition. We found no earlier proof for a fair coin between two candidates, but may have missed one.
- **In Lean:** both theorems of the paper, with nothing assumed beyond Lean's standard axioms. The remarks on distributions of voters and linear programs, and the further bounds (1792/671 for the fair coin, 23/9 for arbitrary probabilities) and examples in Section 11, are proved only on paper.
- **Written by:** GPT-6.3 Astra and Claude Opus 5.6. The paper says what each contributed. Not peer reviewed.

## Checking the Lean proof

[`CoinChallenge.lean`](CoinChallenge.lean) holds only the definitions and the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
