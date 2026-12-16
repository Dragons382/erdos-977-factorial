# Erdős Problem 977, factorial question: P(n! + 1) / n → ∞

A Lean 4 proof that the largest prime factor of n! + 1, divided by n, tends to infinity.

## The question

On [erdosproblems.com/977](https://www.erdosproblems.com/977), after the (solved) question about P(2ⁿ − 1),
Erdős [Er65b] also asks about P(n! + 1). The page lists this case as open.
Murty and Wong (2002) showed it follows from the abc conjecture.

This repository proves it in Lean, using OpenAI's Lean proof of the abc conjecture.

## Statement

Copied exactly from formal-conjectures, `Erdos977.erdos_977.variants.factorial`:

~~~lean
theorem erdos_977_factorial :
    Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop
~~~

`Nat.maxPrimeFac` is Mathlib's largest-prime-factor function. The theorem has **no hypotheses**.

## The argument (three steps)

1. Every prime dividing n!·(n! + 1) is at most n + P(n! + 1).
   So rad(n!·(n! + 1)) ≤ primorial(n + P) ≤ 4^(n + P).
2. Apply abc with ε = 1 to n! + 1 = n! + 1:
   n! + 1 < K · rad(n!·(n! + 1))² ≤ K · 16^(n + P).
3. If P(n! + 1) < N·n, this gives n! < K · (16^(N+1))ⁿ, which fails for large n
   because xⁿ / n! → 0. So P(n! + 1)/n eventually exceeds every N.

(Murty–Wong's argument gives the stronger bound P(n! + 1) > (1 + o(1)) n log n.)

## Verification

~~~
'Erdos977Factorial.erdos_977_factorial' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Full output is in `build.log`. No `sorry`, no extra axioms.

## Dependencies

| Item | Version |
|---|---|
| openai/math | commit `d8a83e95f2784780115951f4e26343f0de305676` |
| Mathlib | `d13f23b723` |
| Lean | `leanprover/lean4:v4.34.1` |

The only non-Mathlib input is `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` from openai/math.

## How to check it

~~~bash
git clone https://github.com/openai/math openai-math
cd openai-math && git checkout d8a83e95f2784780115951f4e26343f0de305676 && cd lean
lake exe cache get && lake build OAI.NumberTheory.ABC.Main
lake env lean /path/to/Erdos977Factorial.lean
~~~

## Important caveats

- **This rests on OpenAI's abc proof** (released 12 December 2026), which has not yet had independent
  human review. Lean checks that the proof is complete, but the correctness of OpenAI's argument
  is still being examined by the community.
- This settles the factorial question mentioned on the #977 page, not #977 itself,
  which was already solved by Stewart (2013).
- No human mathematician has refereed this proof.

## Credits

- Erdős, for the question [Er65b].
- Murty and Wong, for the abc-conditional result and idea.
- OpenAI (openai/math), for the Lean proof of abc.
- The formal-conjectures project, for the formal statement.

Written with AI assistance (Claude, Anthropic), disclosed. Verified locally in Lean.

## License

Apache-2.0.
