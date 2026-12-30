# Lean proofs for "Identification and inference in entry games with uncertain conduct"

[![Check the proofs](https://github.com/aaradill/entry-games-uncertain-conduct-lean/actions/workflows/check.yml/badge.svg)](https://github.com/aaradill/entry-games-uncertain-conduct-lean/actions/workflows/check.yml)

This repository contains the proofs of the paper by Andrés Aradillas-López, written in [Lean 4](https://lean-lang.org) with the library [Mathlib](https://github.com/leanprover-community/mathlib4). Lean is a proof assistant, i.e, a program that checks every step of a proof. There are no unfinished proofs, and all the theorems in the files use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## How to check the proofs

**1. On this page.** GitHub rebuilds every proof after each change. The badge above shows the result, and the tab *Actions* has the full record.

**2. In your browser, with nothing to install.** With a free GitHub account: click *Code*, then *Codespaces*, then *Create codespace on main*. The first start downloads Lean and the compiled Mathlib and takes several minutes. Then type in the terminal

```
lake build
lake env lean AxiomCheck.lean
```

You can also open any file in the folder `EntryGame`, place the cursor inside a proof, and see what remains to be proved at that point.

**3. On your computer.** Install [Lean](https://lean-lang.org/install/) and git, and then

```
git clone https://github.com/aaradill/entry-games-uncertain-conduct-lean
cd entry-games-uncertain-conduct-lean
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

`lake exe cache get` downloads the compiled Mathlib, several gigabytes. `lake build` ends without errors if every proof is correct. The last command prints the axioms behind the main results, and then checks every theorem in the files.

## Where each result of the paper is

The main statement is in bold. Numbers with an S refer to the Online Supplement. The results are stated for one arbitrary parameter value. JPM is joint profit maximization, and PSNE is a pure-strategy Nash equilibrium.

| Paper | File | Lean |
|---|---|---|
| Assumptions G1, G2 and B1, as random variables | `Bridge.lean`, `Model.lean`, `Final.lean` | `RV`, `NoTies`, `noTies_of_density` |
| Lemma 3.1, moment equality for no entry | `Bridge.lean` | **`RV.S0`** |
| Lemma 3.2, set of predictions given (X,Z,ν) | `Model.lean`, `Bridge.lean` | **`Mech.cond_eq`**, **`exists_mech`**, `RV.to_mech`, `from_mech` |
| Proposition 3.1, sharp identified set | `Final.lean`, `Sharp.lean`, `Core.lean` | **`obs_equiv`**, `sharp_set`, `selection_core` |
| Remark 3.2, number of entrants | `Sharp.lean` | `entrants_set`, `F2_le` |
| Proposition 3.2, JPM as Nash play with pooled effects | `Game.lean`, `Effects32.lean` | **`jpm_isPSNE_pooled`**, **`jpm_multiple`**, **`mixture_of_model`**, **`model_of_mixture`**, `mixture_same_cond_x` |
| Proposition 3.3, selection that may depend on ε | `EpsRV.lean`, `Eps.lean` | **`eps_obs_equiv`**, `eps_sharp_set`, `sharp_subset_eps` |
| None of the six inequalities after Proposition 3.3 is redundant (Section S3) | `Minimal6.lean` | `minimal_six` |
| Proposition 3.4, uniform coverage of the confidence set, for the moment functions of the paper | `Moments34.lean`, `P34Final.lean`, `P34Unif.lean` | **`prop34_ours`**, `prop34_ours_paper`, `prop34_ours_others`, `cls_ours`, `P34.prop34_KS3` |
| Section S2.1, the same with simulated moments | `SimMoments.lean`, `SimEta0.lean` | `cls_sim`, `prop34_sim`, `prop35_sim`, `prop34_sim_eta0`, `prop35_sim_eta0` |
| Section S11.3, the case η = 0 | `Moments34.lean`, `P34Final.lean` | `prop34_ours_eta0`, `prop35_ours_eta0`, `P34.prop34_KS3_eta0` |
| Proposition 3.5, two-step confidence sets | `Moments34.lean`, `P35Gen.lean`, `P35.lean` | **`prop35_ours`**, `P34.prop35_gen` |
| Section 3.7, gains from JPM and from deviating | `Gains.lean`, `Gains37.lean`, `Deviate37.lean` | `jc_decomp`, `Env.gain_expect`, `Env.expect_order`, `Env.expect_lo_pos_iff`, `dev_gain`, `Env.expect_dev`, `Env.expect_uC_pos_iff` |
| Section 3.7, simultaneous coverage by projection | `Coverage.lean` | `projection_covers` |
| Section S4.1, discount factors that sustain JPM, and Remark S4.1 on transfers | `Gains.lean` | `crit_iff`, `pooled_crit`, `transfer_iff`, `phiT_forms` |
| Remark S4.2, profit weights | `Gains.lean`, `Game.lean` | `psne_pareto`, `corr_third`, `weighted_psne_iff` |
| Section S5, a given function π | `Sharp.lean` | `param_pi_set` |
| Section S5.4, quadratic splines, and a tolerance | `Splines2.lean`, `Splines.lean`, `Eta.lean` | `QKnots.QB_nonneg`, `QKnots.QB_sum`, `QKnots.hq_mono_iff`, `QKnots.hq_anti_iff`, `h3_eq_h5`, `eta_condition` |
| Section S6, the three equilibria with mixed strategies | `MixedEq.lean` | `ne_multiple`, `ne_pure` |
| Proposition S6.1, sharp set with mixed strategies | `MixedRV.lean`, `Mixed.lean` | **`mixed_obs_equiv`** |
| Proposition S6.2, unrestricted equilibrium selection | `UnresRV.lean`, `Unres.lean`, `Strict.lean` | **`unrestricted_obs_equiv`**, `mixed_subset_unrestricted`, `Ex.strict` |
| Proposition S6.3, mixed strategies with a given π | `MixedRV.lean` | **`mixed_param_obs_equiv`** |

All names are in the namespace `EntryGame`. The laws of large numbers and the central limit theorems used for Propositions 3.4 and 3.5, including the ones for the bootstrap, are proved here (`P34Lln.lean`, `P34Clt.lean`, `P34Boot.lean`), and are not assumed.

## What is not covered

- The coverage of the first step in Proposition 3.5 is a hypothesis, as in the paper. The likelihood-ratio result behind it is not proved here.
- That the six inequalities after Proposition 3.3 form the smallest core-determining class is a result of the literature, cited in the paper. Here it is proved that none of them is redundant.
- Games with more than two players, the Monte Carlo experiments and the empirical illustration are not part of this repository.

Lean checks that each proof is correct. It cannot check that a statement written in Lean says the same as the statement in the paper. The table above is meant to make that comparison easy.

## Notation

`x` collects the observables (X,Z), `n` is ν and `e` is (ε₁, ε₂). `t1`, `t2` are the indices X'β, `D1`, `D2` the strategic-interaction effects, `F` is the distribution of ε, `Q` that of the outcome given the observables, and `P0` the probability that no firm enters. An outcome is a pair of `true` (enter) and `false` (stay out).

## Versions and license

Lean and Mathlib v4.37.0-rc2, fixed in `lean-toolchain` and `lake-manifest.json`. MIT license. The Lean code was written with the assistance of Claude (Anthropic).
