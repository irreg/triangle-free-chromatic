/-
TriangleFreeChromatic.lean
==========================

Chromatic number of triangle-free graphs:
  χ(G) ≤ (2·√(2/e) + o(1)) · √(n / log n)   for every triangle-free graph G on n vertices,
and, as a corollary, for Erdős Problem 1013,
  h₃(k) ≥ (e/4 − o(1)) · k² · log k.

MAIN THEOREMS (plain words)

* `Erdos1104Upper.thm3_chi_bound`   (Theorem 3)
    For every γ ∈ (0, 1] there is N₁ such that for every N ≥ N₁, every triangle-free simple
    graph on N vertices has a proper colouring with at most
        (2·√(2/e) + γ) · √(N / log N)
    colours.  2·√(2/e) = 1.71552...; the previous best constant was 2 (Davies–Illingworth,
    SIAM J. Discrete Math. 36 (2022)).  There is no extra hypothesis on the graph.

* `OMA.Erdos1013Opus.h3_lower_e4`   (Corollary)
    For every ε > 0 and all sufficiently large k,
        (e/4 − ε) · k² · log k ≤ h₃(k),
    where e = `Real.exp 1` and h₃(k) = `Erdos1013.h3 k` (formal-conjectures,
    FormalConjectures/ErdosProblems/1013.lean) is the least n such that some triangle-free
    graph on n vertices has chromatic number k.  e/4 = 0.67957...; the previous best constant
    was 1/2 (`Erdos1013.erdos_1013.variants.lower`).  The statement has the shape of that
    upstream statement with 1/2 replaced by e/4.

Other statements proved in this file:
* `OMA.Erdos1013Opus.h3_lower_e4'`: the corollary in the form "for every c < e/4,
  h₃(k) ≥ c · k² · log k for all large k".
* `OMA.Erdos1013Opus.variants_lower_of_h3_lower_e4`: the corollary implies the upstream
  statement `Erdos1013.erdos_1013.variants.lower` (constant 1/2), as a check on its form.
* `OMA.Erdos1013Opus.h3_sup_bound`: Theorem 3 for f(n) = the maximum chromatic number of a
  triangle-free graph on n vertices, f(n) ≤ (2·√(2/e) + ε) · √n / √(log n) for all large n.
  The `sSup` there is the body of `Erdos1104.triangleFreeMaxChromatic n`
  (FormalConjectures/ErdosProblems/1104.lean), written out because that file is not imported.
* `Erdos1104Upper.c4_chi_bound`, `Erdos1104Upper.codeg_chi_bound` (Theorem 2): the same
  bound, with a simpler proof, for triangle-free graphs with few 4-cycles or small codegrees.
* `OMA.solution`: the earlier bound h₃(k) ≥ (1/2 − ε) · k² · log k (Davies–Illingworth),
  kept for comparison.  Its steps `OMA.msl_closed_H2` (Mycielski graphs: every chromatic
  number occurs) and `OMA.msl_closed_H3` (h₃(k) is attained) are used by the corollary.
  Theorem 2 and `OMA.solution` are not needed by the two main theorems.

AXIOMS
  `#print axioms` for `Erdos1104Upper.thm3_chi_bound` and `OMA.Erdos1013Opus.h3_lower_e4`:
  [propext, Classical.choice, Quot.sound].  No sorry, no native_decide, no new axioms.

VERSIONS
  Lean toolchain       leanprover/lean4:v4.33.1
  Mathlib              commit 0df444a360eaa60ab8c11dca51a86af692955474 (tag v4.33.1),
                       the version pinned by formal-conjectures at the commit below
  formal-conjectures   https://github.com/google-deepmind/formal-conjectures
                       commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53

HOW TO CHECK
  git clone https://github.com/google-deepmind/formal-conjectures
  cd formal-conjectures
  git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
  lake exe cache get
  lake build "FormalConjectures.ErdosProblems.«1013»"
  lake env lean /path/to/TriangleFreeChromatic.lean
  About 6 minutes on 2 CPU cores (366 s measured); peak resident memory about 9.6 GB, most
  of it memory-mapped Mathlib .olean files.  The run must end without errors (linter warnings only).  To see the
  axioms, append
    #print axioms Erdos1104Upper.thm3_chi_bound
    #print axioms OMA.Erdos1013Opus.h3_lower_e4
  to the file and run it again.

PROVENANCE
  The section `Erdos1104Upper` at the start of the file (Molloy's theorem via Bernshteyn's
  proof, and the Davies–Illingworth induction) is reused, essentially unchanged, from an
  existing formal proof of `erdos_1104.variants.upper`; see the comment there.  The new parts
  are in the namespaces `OMA.Erdos1013Opus` and the later `Erdos1104Upper` blocks: Lemma C
  (minimax covering via Mathlib's Sion theorem), phase 1 with its variance bound, the MinHash
  neighbour-pivot partition with the key (capture) lemma, the label analysis, the window
  pigeonhole, the assembly, and the h₃ corollary.
-/

import FormalConjectures.ErdosProblems.«1013»
import Mathlib


-- VERIFIED REDUCTION Erdos1013.erdos_1013.variants.lower.R1

/-! The lower bound for h_3(k) from the upper bound for the maximum chromatic number f(n)
of a triangle-free graph on n vertices. Davies and Illingworth, The chi-Ramsey problem for
triangle-free graphs, SIAM J. Discrete Math. 36 (2022), give
f(n) ≤ (2 + o(1)) (n / log n)^(1/2). Triangle-free graphs of every chromatic number exist
(Mycielski 1955), so h_3(k) is attained by a graph on n = h_3(k) vertices, which gives
k ≤ n and k ≤ f(n). An elementary inversion of k ≤ (2 + δ) (n / log n)^(1/2) then shows
n ≥ (1/2 - ε) k^2 log k for large k. -/

namespace OMA.R_Erdos1013_erdos_1013_variants_lower_R1
open Filter

/-- The upper bound of Davies and Illingworth for the maximum chromatic number of a
triangle-free graph on n vertices. -/
def H1 : Prop := ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  ((sSup {χ : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = χ} : ℕ) : ℝ)
    ≤ (2 + ε) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ))

/-- Mycielski: triangle-free graphs of every chromatic number exist. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k →
  ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k

/-- When such a graph exists, a graph on h_3(k) vertices attains chromatic number k. -/
def H3 : Prop := ∀ k : ℕ, 1 ≤ k →
  (∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k) →
  k ≤ Erdos1013.h3 k ∧
    k ≤ sSup {χ : ℕ | ∃ G : SimpleGraph (Fin (Erdos1013.h3 k)),
      G.CliqueFree 3 ∧ G.chromaticNumber = χ}

/-- The inversion of the bound k ≤ (2 + δ) (n / log n)^(1/2). -/
def H4 : Prop := ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
  (k : ℝ) ≤ (2 + δ) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) →
    (1 / 2 - ε) * (k : ℝ) ^ 2 * Real.log k ≤ n

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos1013.erdos_1013.variants.lower := by
  intro hup hmyc hbridge hinv ε hε
  obtain ⟨δ, hδ, hk⟩ := hinv ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hup δ hδ)
  filter_upwards [hk, eventually_ge_atTop (max N₀ 1)] with k hkn hkN
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hkN
  have hkN₀ : N₀ ≤ k := le_trans (le_max_left _ _) hkN
  obtain ⟨hle, hsup⟩ := hbridge k hk1 (hmyc k hk1)
  have hf := hN₀ (Erdos1013.h3 k) (le_trans hkN₀ hle)
  have hsup' : (k : ℝ) ≤ ((sSup {χ : ℕ | ∃ G : SimpleGraph (Fin (Erdos1013.h3 k)),
      G.CliqueFree 3 ∧ G.chromaticNumber = χ} : ℕ) : ℝ) := by exact_mod_cast hsup
  exact hkn (Erdos1013.h3 k) (hsup'.trans hf)

end OMA.R_Erdos1013_erdos_1013_variants_lower_R1


-- MERGED VERIFIED STEP Erdos1013.erdos_1013.variants.lower.R1.H1

-- Adapted from the proof of Erdos1104.erdos_1104.variants.upper by @irwincollin
-- (open-math-agents pull request 7358): the same Davies-Illingworth bound, with the
-- maximum chromatic number written inline as in this step. Only the final statement changed.

/-!
Upper bound for Erdős Problem 1104 (Davies–Illingworth 2022):
triangle-free graphs on `n` vertices have chromatic number at most `(2 + o(1)) * sqrt (n / log n)`,
proved via Bernshteyn's short proof of Molloy's theorem (`(1 + o(1)) * Δ / log Δ`)
and the Davies–Illingworth induction on `n`.
-/

namespace Erdos1104Upper

open Filter SimpleGraph
open scoped Real

noncomputable section

section LLL

private def good {Ω I : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : I → Finset Ω) (T : Finset I) : Finset Ω :=
  Finset.univ.filter (fun ω => ∀ j ∈ T, ω ∉ A j)

private lemma good_empty {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] (A : I → Finset Ω) :
    good A ∅ = Finset.univ := by
  ext ω
  simp [good]

private lemma good_insert {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq I]
    (A : I → Finset Ω) (i : I) (T : Finset I) :
    good A (insert i T) = (good A T).filter (fun ω => ω ∉ A i) := by
  ext ω
  simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    forall_eq_or_imp]
  exact and_comm

private lemma good_card_split {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq I]
    (A : I → Finset Ω) (i : I) (T : Finset I) :
    (good A T).card = (good A (insert i T)).card + (A i ∩ good A T).card := by
  rw [good_insert]
  have hsub : A i ∩ good A T = (good A T).filter (fun ω => ω ∈ A i) := by
    ext ω
    simp [and_comm]
  rw [hsub]
  have h := Finset.card_filter_add_card_filter_not (s := good A T) (p := fun ω => ω ∈ A i)
  omega

private lemma good_antitone {Ω I : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : I → Finset Ω) {T₁ T₂ : Finset I} (h : T₁ ⊆ T₂) :
    good A T₂ ⊆ good A T₁ := by
  intro ω hω
  simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  intro j hj
  exact hω j (h hj)

private lemma one_sub_mul_le_pow_aux (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * a ≤ (1 - a) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_pow_aux a ha0 ha1 n
    have hmul : (1 - (n : ℝ) * a) * (1 - a) ≤ (1 - a) ^ n * (1 - a) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (n : ℝ) * a ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg a)
    rw [pow_succ]
    push_cast
    nlinarith

private lemma lll_step_chain {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq I]
    (A : I → Finset Ω) (α : ℝ) (hα1 : α ≤ 1) (n : ℕ)
    (ih : ∀ U : Finset I, U.card < n → ∀ j ∉ U,
      ((good A U).card : ℝ) * (1 - α) ≤ ((good A (insert j U)).card : ℝ)) :
    ∀ S T₂ : Finset I, Disjoint S T₂ → (S ∪ T₂).card ≤ n →
      ((good A T₂).card : ℝ) * (1 - α) ^ S.card ≤ ((good A (S ∪ T₂)).card : ℝ) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro T₂ _ _
    simp
  | @insert x S₀ hx ihS =>
    intro T₂ hdisj hcard
    have hdisj₀ : Disjoint S₀ T₂ := hdisj.mono_left (Finset.subset_insert x S₀)
    have hxT₂ : x ∉ T₂ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x S₀)
    have hxU : x ∉ S₀ ∪ T₂ := by simp [hx, hxT₂]
    have hsub : S₀ ∪ T₂ ⊂ insert x S₀ ∪ T₂ := by
      rw [Finset.insert_union]
      exact Finset.ssubset_insert hxU
    have hcard₀_lt : (S₀ ∪ T₂).card < n :=
      lt_of_lt_of_le (Finset.card_lt_card hsub) hcard
    have h1 : ((good A T₂).card : ℝ) * (1 - α) ^ S₀.card ≤ ((good A (S₀ ∪ T₂)).card : ℝ) :=
      ihS T₂ hdisj₀ hcard₀_lt.le
    have h2 : ((good A (S₀ ∪ T₂)).card : ℝ) * (1 - α) ≤
        ((good A (insert x (S₀ ∪ T₂))).card : ℝ) :=
      ih (S₀ ∪ T₂) hcard₀_lt x hxU
    rw [Finset.insert_union, Finset.card_insert_of_notMem hx, pow_succ]
    calc
      ((good A T₂).card : ℝ) * ((1 - α) ^ S₀.card * (1 - α))
          = ((good A T₂).card : ℝ) * (1 - α) ^ S₀.card * (1 - α) := by ring
      _ ≤ ((good A (S₀ ∪ T₂)).card : ℝ) * (1 - α) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ ((good A (insert x (S₀ ∪ T₂))).card : ℝ) := h2

theorem lll_symmetric {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I]
    [Nonempty Ω]
    (A : I → Finset Ω) (Γ : I → Finset I) (p : ℝ) (d : ℕ)
    (hp : 0 ≤ p) (hpd : 4 * p * ((d : ℝ) + 1) ≤ 1)
    (hΓ : ∀ i, (Γ i).card ≤ d)
    (hlop : ∀ i : I, ∀ T : Finset I, i ∉ T → (∀ j ∈ T, j ∉ Γ i) →
      ((A i ∩ good A T).card : ℝ) ≤ p * ((good A T).card : ℝ)) :
    ∃ ω : Ω, ∀ i : I, ω ∉ A i := by
  have hp4 : 4 * p ≤ 1 := by
    have hd0 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    nlinarith
  have h2p0 : 0 ≤ 2 * p := by linarith
  have h2p1 : 2 * p ≤ 1 := by linarith
  have hmain : ∀ n : ℕ, ∀ T : Finset I, T.card ≤ n → ∀ i ∉ T,
      ((good A T).card : ℝ) * (1 - 2 * p) ≤ ((good A (insert i T)).card : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTn i hiT
      let S₁ : Finset I := T ∩ Γ i
      let S₂ : Finset I := T \ Γ i
      have hT_eq : S₁ ∪ S₂ = T := by
        ext x
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hdisj : Disjoint S₁ S₂ := disjoint_sdiff_self_right.mono_left Finset.inter_subset_right
      have hS₁_le : S₁.card ≤ d :=
        (Finset.card_le_card Finset.inter_subset_right).trans (hΓ i)
      have hiS₂ : i ∉ S₂ := fun h => hiT (Finset.sdiff_subset h)
      have hS₂_Γ : ∀ j ∈ S₂, j ∉ Γ i := fun j hj => (Finset.mem_sdiff.mp hj).2
      have hbad_le : ((A i ∩ good A T).card : ℝ) ≤ p * ((good A S₂).card : ℝ) := by
        have hsub : A i ∩ good A T ⊆ A i ∩ good A S₂ :=
          Finset.inter_subset_inter_left (good_antitone A Finset.sdiff_subset)
        have h1 : ((A i ∩ good A T).card : ℝ) ≤ ((A i ∩ good A S₂).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        exact h1.trans (hlop i S₂ hiS₂ hS₂_Γ)
      have hgood_ge : (1 / 2 : ℝ) * ((good A S₂).card : ℝ) ≤ ((good A T).card : ℝ) := by
        have hih : ∀ U : Finset I, U.card < n → ∀ j ∉ U,
            ((good A U).card : ℝ) * (1 - 2 * p) ≤ ((good A (insert j U)).card : ℝ) :=
          fun U hU => ih U.card hU U le_rfl
        have hchain := lll_step_chain A (2 * p) h2p1 n hih S₁ S₂ hdisj
          (by rw [hT_eq]; exact hTn)
        rw [hT_eq] at hchain
        have hpow_ge : (1 / 2 : ℝ) ≤ (1 - 2 * p) ^ S₁.card := by
          rcases Nat.eq_zero_or_pos S₁.card with h0 | hpos
          · rw [h0, pow_zero]
            norm_num
          · have hpow_mono : (1 - 2 * p) ^ d ≤ (1 - 2 * p) ^ S₁.card :=
              pow_le_pow_of_le_one (by linarith) (by linarith) hS₁_le
            have hbern := one_sub_mul_le_pow_aux (2 * p) h2p0 h2p1 d
            have h4pd : 4 * p * (d : ℝ) ≤ 1 := by
              nlinarith [Nat.cast_nonneg (α := ℝ) d]
            linarith
        calc
          (1 / 2 : ℝ) * ((good A S₂).card : ℝ)
              ≤ (1 - 2 * p) ^ S₁.card * ((good A S₂).card : ℝ) :=
                mul_le_mul_of_nonneg_right hpow_ge (Nat.cast_nonneg _)
          _ = ((good A S₂).card : ℝ) * (1 - 2 * p) ^ S₁.card := mul_comm _ _
          _ ≤ ((good A T).card : ℝ) := hchain
      have hbad_T : ((A i ∩ good A T).card : ℝ) ≤ 2 * p * ((good A T).card : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hgood_ge (by linarith : 0 ≤ 2 * p)]
      have hsplit : ((good A T).card : ℝ) =
          ((good A (insert i T)).card : ℝ) + ((A i ∩ good A T).card : ℝ) := by
        exact_mod_cast good_card_split A i T
      linarith
  have hpos_all : ∀ S : Finset I, 0 < (good A S).card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [good_empty, Finset.card_univ]
      exact Fintype.card_pos
    | @insert i S hi ih =>
      have hstep := hmain S.card S le_rfl i hi
      have hS_pos : (0 : ℝ) < (good A S).card := Nat.cast_pos.mpr ih
      have h12p : (0 : ℝ) < 1 - 2 * p := by linarith
      have hins : (0 : ℝ) < (good A (insert i S)).card :=
        lt_of_lt_of_le (mul_pos hS_pos h12p) hstep
      exact Nat.cast_pos.mp hins
  obtain ⟨ω, hω⟩ := Finset.card_pos.mp (hpos_all Finset.univ)
  simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hω
  exact ⟨ω, fun i => hω i trivial⟩

end LLL

section ListColoring

theorem list_colorable_of_small_deg {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset C) (ℓ colorDeg : ℕ)
    (hℓ4 : 4 ≤ ℓ) (hL : ∀ v, ℓ ≤ (L v).card) (hdeg : 32 * colorDeg ≤ ℓ)
    (hcdeg : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter (fun w => G.Adj v w ∧ c ∈ L w)).card ≤ colorDeg) :
    ∃ f : V → C, (∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → f u ≠ f v) := by
  choose L' hL'sub hL'card using fun v => Finset.exists_subset_card_eq (hL v)
  let α := fun v : V => {c : C // c ∈ L' v}
  have : ∀ v, Nonempty (α v) := fun v => by
    have hpos : 0 < (L' v).card := by rw [hL'card v]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨c, hc⟩⟩
  let Ω := ∀ v : V, α v
  let I := {p : V × V × C // G.Adj p.1 p.2.1 ∧ p.2.2 ∈ L' p.1 ∧ p.2.2 ∈ L' p.2.1}
  let A : I → Finset Ω := fun i =>
    Finset.univ.filter (fun ω : Ω => (ω i.1.1).1 = i.1.2.2 ∧ (ω i.1.2.1).1 = i.1.2.2)
  let Γ : I → Finset I := fun i =>
    Finset.univ.filter (fun j : I => j ≠ i ∧
      (j.1.1 = i.1.1 ∨ j.1.1 = i.1.2.1 ∨ j.1.2.1 = i.1.1 ∨ j.1.2.1 = i.1.2.1))
  have hℓpos : 0 < (ℓ : ℝ) := by positivity
  have hpd : 4 * (1 / (ℓ : ℝ) ^ 2) * ((4 * ℓ * colorDeg : ℕ) + 1 : ℝ) ≤ 1 := by
    have h1 : (ℓ : ℝ) ≥ 4 := by exact_mod_cast hℓ4
    have h2 : 32 * (colorDeg : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hdeg
    have h3 : ((4 * ℓ * colorDeg : ℕ) : ℝ) = 4 * (ℓ : ℝ) * (colorDeg : ℝ) := by push_cast; ring
    rw [h3]
    have h4 : 4 * (1 / (ℓ : ℝ) ^ 2) * (4 * (ℓ : ℝ) * (colorDeg : ℝ) + 1)
        = (16 * (ℓ : ℝ) * (colorDeg : ℝ) + 4) / (ℓ : ℝ) ^ 2 := by ring
    rw [h4, div_le_one (sq_pos_of_pos hℓpos)]
    nlinarith
  have hΓ_card : ∀ i : I, (Γ i).card ≤ 4 * ℓ * colorDeg := by
    intro i
    let atVertex : V → Finset I := fun x =>
      Finset.univ.filter (fun j : I => j.1.1 = x)
    let intoVertex : V → Finset I := fun x =>
      Finset.univ.filter (fun j : I => j.1.2.1 = x)
    have h_at : ∀ x : V, (atVertex x).card ≤ ℓ * colorDeg := by
      intro x
      let tgt : Finset (C × V) := (L' x).biUnion (fun c =>
        (Finset.univ.filter (fun w => G.Adj x w ∧ c ∈ L w)).image (fun w => (c, w)))
      have hinj : Set.MapsTo (fun j : I => (j.1.2.2, j.1.2.1)) (atVertex x) tgt := by
        intro j hj
        simp only [atVertex, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [tgt, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨j.1.2.2, ?_, j.1.2.1, ⟨?_, hL'sub _ j.2.2.2⟩, rfl⟩
        · rw [← hj]; exact j.2.2.1
        · rw [← hj]; exact j.2.1
      have hcard_inj : (atVertex x).card ≤ tgt.card := by
        apply Finset.card_le_card_of_injOn (fun j : I => (j.1.2.2, j.1.2.1)) hinj
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [atVertex, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        ext
        · exact hj₁.trans hj₂.symm
        · exact congrArg Prod.snd heq
        · exact congrArg Prod.fst heq
      have htgt : tgt.card ≤ ℓ * colorDeg := by
        calc tgt.card
            ≤ ∑ c ∈ L' x,
                ((Finset.univ.filter (fun w => G.Adj x w ∧ c ∈ L w)).image (fun w => (c, w))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ c ∈ L' x, (Finset.univ.filter (fun w => G.Adj x w ∧ c ∈ L w)).card := by
              gcongr; exact Finset.card_image_le
          _ ≤ ∑ _c ∈ L' x, colorDeg := by
              gcongr with c hc
              exact hcdeg x c (hL'sub x hc)
          _ = (L' x).card * colorDeg := Finset.sum_const_nat (fun _ _ => rfl)
          _ = ℓ * colorDeg := by rw [hL'card x]
      exact hcard_inj.trans htgt
    have h_into : ∀ x : V, (intoVertex x).card ≤ ℓ * colorDeg := by
      intro x
      have hswap : (intoVertex x).card ≤ (atVertex x).card := by
        apply Finset.card_le_card_of_injOn
          (fun j : I => ⟨(j.1.2.1, j.1.1, j.1.2.2), j.2.1.symm, j.2.2.2, j.2.2.1⟩)
        · intro j hj
          simp only [intoVertex, atVertex, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and] at hj ⊢
          exact hj
        · intro j₁ _ j₂ _ heq
          have h1 := congrArg (fun k : I => k.1.1) heq
          have h2 := congrArg (fun k : I => k.1.2.1) heq
          have h3 := congrArg (fun k : I => k.1.2.2) heq
          ext <;> [exact h2; exact h1; exact h3]
      exact hswap.trans (h_at x)
    have hsub : Γ i ⊆ atVertex i.1.1 ∪ atVertex i.1.2.1 ∪ intoVertex i.1.1 ∪ intoVertex i.1.2.1 := by
      intro j hj
      simp only [Γ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_union, atVertex, intoVertex, Finset.mem_filter, Finset.mem_univ,
        true_and]
      tauto
    calc (Γ i).card
        ≤ (atVertex i.1.1 ∪ atVertex i.1.2.1 ∪ intoVertex i.1.1 ∪ intoVertex i.1.2.1).card :=
          Finset.card_le_card hsub
      _ ≤ (atVertex i.1.1).card + (atVertex i.1.2.1).card +
            (intoVertex i.1.1).card + (intoVertex i.1.2.1).card := by
          have h1 := Finset.card_union_le (atVertex i.1.1 ∪ atVertex i.1.2.1 ∪ intoVertex i.1.1)
            (intoVertex i.1.2.1)
          have h2 := Finset.card_union_le (atVertex i.1.1 ∪ atVertex i.1.2.1) (intoVertex i.1.1)
          have h3 := Finset.card_union_le (atVertex i.1.1) (atVertex i.1.2.1)
          omega
      _ ≤ ℓ * colorDeg + ℓ * colorDeg + ℓ * colorDeg + ℓ * colorDeg := by
          gcongr <;> [exact h_at _; exact h_at _; exact h_into _; exact h_into _]
      _ = 4 * ℓ * colorDeg := by ring
  have hlop : ∀ i : I, ∀ T : Finset I, i ∉ T → (∀ j ∈ T, j ∉ Γ i) →
      ((A i ∩ good A T).card : ℝ) ≤ (1 / (ℓ : ℝ) ^ 2) * ((good A T).card : ℝ) := by
    intro i T hiT hTΓ
    let u := i.1.1
    let v := i.1.2.1
    let c := i.1.2.2
    have huv : u ≠ v := i.2.1.ne
    let W := {w : V // w ≠ u ∧ w ≠ v}
    let ΩW := ∀ w : W, α w.1
    let goodW : Finset ΩW := Finset.univ.filter (fun ωW =>
      ∀ j ∈ T, ∀ hju : j.1.1 ≠ u, ∀ hjv : j.1.1 ≠ v, ∀ hju2 : j.1.2.1 ≠ u, ∀ hjv2 : j.1.2.1 ≠ v,
        ¬ ((ωW ⟨j.1.1, hju, hjv⟩).1 = j.1.2.2 ∧ (ωW ⟨j.1.2.1, hju2, hjv2⟩).1 = j.1.2.2))
    have hT_disj : ∀ j ∈ T, j.1.1 ≠ u ∧ j.1.1 ≠ v ∧ j.1.2.1 ≠ u ∧ j.1.2.1 ≠ v := by
      intro j hjT
      have hne : j ≠ i := fun h => hiT (h ▸ hjT)
      have hnΓ : j ∉ Γ i := hTΓ j hjT
      simp only [Γ, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_or] at hnΓ
      exact hnΓ hne
    let e : Ω ≃ α u × α v × ΩW :=
      { toFun := fun ω => (ω u, ω v, fun w => ω w.1)
        invFun := fun ⟨xu, xv, ωW⟩ w =>
          if hwu : w = u then hwu ▸ xu
          else if hwv : w = v then hwv ▸ xv
          else ωW ⟨w, hwu, hwv⟩
        left_inv := fun ω => by
          funext w
          by_cases hwu : w = u
          · subst hwu; simp
          · by_cases hwv : w = v
            · subst hwv; simp [hwu]
            · simp [hwu, hwv]
        right_inv := fun ⟨xu, xv, ωW⟩ => by
          refine Prod.ext (by simp) (Prod.ext (by simp [huv.symm]) ?_)
          funext ⟨w, hwu, hwv⟩
          simp [hwu, hwv] }
    have hgood_iff : ∀ ω : Ω, ω ∈ good A T ↔ (e ω).2.2 ∈ goodW := by
      intro ω
      simp only [good, goodW, A, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [e]
      constructor
      · intro h j hjT _ _ _ _ hpair
        exact h j hjT hpair
      · intro h j hjT hpair
        obtain ⟨h1, h2, h3, h4⟩ := hT_disj j hjT
        exact h j hjT h1 h2 h3 h4 hpair
    have hA_iff : ∀ ω : Ω, ω ∈ A i ∩ good A T ↔
        ((e ω).1.1 = c ∧ (e ω).2.1.1 = c ∧ (e ω).2.2 ∈ goodW) := by
      intro ω
      rw [Finset.mem_inter, hgood_iff]
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, e]
      tauto
    have hcard_good : (good A T).card = ℓ * ℓ * goodW.card := by
      have h1 : (good A T).card =
          (Finset.univ.filter (fun p : α u × α v × ΩW => p.2.2 ∈ goodW)).card := by
        refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
        · intro ω hω; simpa [hgood_iff] using hω
        · intro ω₁ _ ω₂ _ heq; exact e.injective heq
        · intro p hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          rw [hgood_iff, e.apply_symm_apply]
          simpa using hp
      have h2 : Finset.univ.filter (fun p : α u × α v × ΩW => p.2.2 ∈ goodW) =
          (Finset.univ : Finset (α u)) ×ˢ ((Finset.univ : Finset (α v)) ×ˢ goodW) := by
        ext ⟨xu, xv, ωW⟩
        simp
      rw [h1, h2, Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
        Fintype.card_coe, Fintype.card_coe, hL'card u, hL'card v, mul_assoc]
    have hcard_bad : (A i ∩ good A T).card = goodW.card := by
      have hcu : (Finset.univ.filter (fun x : α u => x.1 = c)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨⟨c, i.2.2.1⟩, ?_⟩
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      have hcv : (Finset.univ.filter (fun x : α v => x.1 = c)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨⟨c, i.2.2.2⟩, ?_⟩
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      have h1 : (A i ∩ good A T).card =
          (Finset.univ.filter (fun p : α u × α v × ΩW =>
            p.1.1 = c ∧ p.2.1.1 = c ∧ p.2.2 ∈ goodW)).card := by
        refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
        · intro ω hω; simpa [hA_iff] using hω
        · intro ω₁ _ ω₂ _ heq; exact e.injective heq
        · intro p hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          rw [hA_iff, e.apply_symm_apply]
          simpa using hp
      have h2 : Finset.univ.filter (fun p : α u × α v × ΩW =>
            p.1.1 = c ∧ p.2.1.1 = c ∧ p.2.2 ∈ goodW) =
          (Finset.univ.filter (fun x : α u => x.1 = c)) ×ˢ
            ((Finset.univ.filter (fun x : α v => x.1 = c)) ×ˢ goodW) := by
        ext ⟨xu, xv, ωW⟩
        simp
      rw [h1, h2, Finset.card_product, Finset.card_product, hcu, hcv, one_mul, one_mul]
    rw [hcard_bad, hcard_good]
    push_cast
    rw [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hℓpos)]
    ring_nf
    exact le_rfl
  obtain ⟨ω, hω⟩ := lll_symmetric A Γ (1 / (ℓ : ℝ) ^ 2) (4 * ℓ * colorDeg)
    (by positivity) hpd hΓ_card hlop
  refine ⟨fun v => (ω v).1, fun v => hL'sub v (ω v).2, ?_⟩
  intro u v huv heq
  dsimp only at heq
  have hv2 : (ω u).1 ∈ L' v := by rw [heq]; exact (ω v).2
  have hi := hω ⟨(u, v, (ω u).1), huv, (ω u).2, hv2⟩
  exact hi (by simp [A, heq])

end ListColoring

section Concentration

private def validPart {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (A : S → Finset C) : Finset (S → Option C) :=
  Finset.univ.filter (fun ω => ∀ s c, ω s = some c → c ∈ A s)

private lemma validPart_card {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (A : S → Finset C) :
    (validPart A).card = ∏ s : S, ((A s).card + 1) := by
  let optA (s : S) : Finset (Option C) := insert none ((A s).image some)
  have heq : validPart A = Fintype.piFinset optA := by
    ext ω
    simp only [validPart, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      optA, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro h s
      cases hs : ω s with
      | none => left; rfl
      | some c => right; exact ⟨c, h s c hs, rfl⟩
    · intro h s c hsc
      rcases h s with h0 | ⟨d, hd, hdeq⟩
      · simp [hsc] at h0
      · rw [hsc] at hdeq
        cases hdeq
        exact hd
  rw [heq, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun s _ => ?_
  have hnot : none ∉ (A s).image some := by simp
  dsimp only [optA]
  rw [Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (Option.some_injective C), add_comm]

private lemma validPart_card_pos {S C : Type*} [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C] (A : S → Finset C) :
    0 < (validPart A).card := by
  rw [validPart_card]
  exact Finset.prod_pos fun _ _ => Nat.succ_pos _

theorem chernoff_upper_indep {S C : Type*} [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C]
    (A : S → Finset C) (t μ : ℝ)
    (hμ : ∑ s : S, (1 : ℝ) / ((A s).card + 1 : ℝ) ≤ μ) :
    (((validPart A).filter (fun ω =>
        t ≤ ((Finset.univ.filter (fun s : S => ω s = none)).card : ℝ))).card : ℝ)
      ≤ Real.exp (μ - Real.log 2 * t) * ((validPart A).card : ℝ) := by
  let X : (S → Option C) → ℕ := fun ω => (Finset.univ.filter (fun s : S => ω s = none)).card
  let optA (s : S) : Finset (Option C) := insert none ((A s).image some)
  have hpi : validPart A = Fintype.piFinset optA := by
    ext ω
    simp only [validPart, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      optA, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro h s
      cases hs : ω s with
      | none => left; rfl
      | some c => right; exact ⟨c, h s c hs, rfl⟩
    · intro h s c hsc
      rcases h s with h0 | ⟨d, hd, hdeq⟩
      · simp [hsc] at h0
      · rw [hsc] at hdeq
        cases hdeq
        exact hd
  have hexp_sum : ∑ ω ∈ validPart A, (2 : ℝ) ^ (X ω) =
      ∏ s : S, (((A s).card : ℝ) + 2) := by
    have hterm : ∀ ω : S → Option C, (2 : ℝ) ^ (X ω) =
        ∏ s : S, if ω s = none then (2 : ℝ) else 1 := by
      intro ω
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    simp_rw [hterm, hpi]
    rw [← Finset.prod_univ_sum optA (fun _ x => if x = none then (2 : ℝ) else 1)]
    refine Finset.prod_congr rfl fun s _ => ?_
    have hnot : none ∉ (A s).image some := by simp
    dsimp only [optA]
    rw [Finset.sum_insert hnot]
    simp only [↓reduceIte]
    have hs2 : ∑ x ∈ (A s).image some, (if x = none then (2 : ℝ) else (1 : ℝ)) =
        ((A s).card : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ h => Option.some_injective C h)]
      simp
    linarith
  have hprod_bound : (∏ s : S, (((A s).card : ℝ) + 2)) ≤
      Real.exp μ * ((validPart A).card : ℝ) := by
    have hcardΩ : ((validPart A).card : ℝ) = ∏ s : S, (((A s).card : ℝ) + 1) := by
      rw [validPart_card]
      push_cast
      rfl
    have hfac : (∏ s : S, (((A s).card : ℝ) + 2)) =
        (∏ s : S, (1 + (1 : ℝ) / ((A s).card + 1 : ℝ))) *
          (∏ s : S, (((A s).card : ℝ) + 1)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      have hpos : (0 : ℝ) < ((A s).card : ℝ) + 1 := by positivity
      field_simp
      ring
    have hexp_prod : (∏ s : S, (1 + (1 : ℝ) / ((A s).card + 1 : ℝ))) ≤ Real.exp μ := by
      calc (∏ s : S, (1 + (1 : ℝ) / ((A s).card + 1 : ℝ)))
          ≤ ∏ s : S, Real.exp ((1 : ℝ) / ((A s).card + 1 : ℝ)) := by
            refine Finset.prod_le_prod (fun s _ => by positivity) fun s _ => ?_
            linarith [Real.add_one_le_exp ((1 : ℝ) / ((A s).card + 1 : ℝ))]
        _ = Real.exp (∑ s : S, (1 : ℝ) / ((A s).card + 1 : ℝ)) := by
            rw [Real.exp_sum]
        _ ≤ Real.exp μ := Real.exp_le_exp.mpr hμ
    rw [hfac, hcardΩ]
    exact mul_le_mul_of_nonneg_right hexp_prod
      (Finset.prod_nonneg fun s _ => Nat.cast_add_one_pos ((A s).card) |>.le)
  have hmarkov : (2 : ℝ) ^ t *
      (((validPart A).filter (fun ω => t ≤ (X ω : ℝ))).card : ℝ) ≤
      ∑ ω ∈ validPart A, (2 : ℝ) ^ (X ω) := by
    calc (2 : ℝ) ^ t * (((validPart A).filter (fun ω => t ≤ (X ω : ℝ))).card : ℝ)
        = ∑ _ω ∈ (validPart A).filter (fun ω => t ≤ (X ω : ℝ)), (2 : ℝ) ^ t := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ω ∈ (validPart A).filter (fun ω => t ≤ (X ω : ℝ)), (2 : ℝ) ^ (X ω) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          simp only [Finset.mem_filter] at hω
          have hpow : (2 : ℝ) ^ (X ω) = (2 : ℝ) ^ (X ω : ℝ) := (Real.rpow_natCast 2 (X ω)).symm
          rw [hpow]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hω.2
      _ ≤ ∑ ω ∈ validPart A, (2 : ℝ) ^ (X ω) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have hrpow : (2 : ℝ) ^ t = Real.exp (Real.log 2 * t) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hrpow_pos : (0 : ℝ) < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
  have hsum_le : ∑ ω ∈ validPart A, (2 : ℝ) ^ (X ω) ≤
      Real.exp μ * ((validPart A).card : ℝ) := by
    rw [hexp_sum]
    exact hprod_bound
  have h1 : (2 : ℝ) ^ t *
      (((validPart A).filter (fun ω => t ≤ (X ω : ℝ))).card : ℝ) ≤
      Real.exp μ * ((validPart A).card : ℝ) := hmarkov.trans hsum_le
  have hdiv : (((validPart A).filter (fun ω => t ≤ (X ω : ℝ))).card : ℝ) ≤
      Real.exp μ * ((validPart A).card : ℝ) / (2 : ℝ) ^ t :=
    (le_div_iff₀' hrpow_pos).mpr h1
  calc (((validPart A).filter (fun ω => t ≤ (X ω : ℝ))).card : ℝ)
      ≤ Real.exp μ * ((validPart A).card : ℝ) / (2 : ℝ) ^ t := hdiv
    _ = (Real.exp μ / Real.exp (Real.log 2 * t)) * ((validPart A).card : ℝ) := by
        rw [hrpow]; ring
    _ = Real.exp (μ - Real.log 2 * t) * ((validPart A).card : ℝ) := by
        rw [Real.exp_sub]

private def availColors {S C : Type*} [Fintype S] [Fintype C] [DecidableEq C]
    (ω : S → Option C) : Finset C :=
  Finset.univ.filter (fun c : C => ∀ s : S, ω s ≠ some c)

private def blockedColors {S C : Type*} [Fintype S] [Fintype C] [DecidableEq C]
    (ω : S → Option C) : Finset C :=
  Finset.univ.filter (fun c : C => ∃ s : S, ω s = some c)

private lemma avail_card_add_blocked_card {S C : Type*} [Fintype S] [Fintype C] [DecidableEq C]
    (ω : S → Option C) :
    (availColors ω).card + (blockedColors ω).card = Fintype.card C := by
  have hcompl : blockedColors ω = Finset.univ \ availColors ω := by
    ext c
    simp [blockedColors, availColors]
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hle := Finset.card_le_univ (availColors ω)
  omega

private def hitCount {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (A : S → Finset C) (T : Finset C) : ℕ :=
  ((validPart A).filter (fun ω => ∀ c ∈ T, ∃ s : S, ω s = some c)).card

private lemma hitCount_mono_erase {S C : Type*} [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C]
    (A : S → Finset C) (T : Finset C) (x : C) (hx : x ∉ T) (s₀ : S) :
    let A' := fun s : S => if s = s₀ then (A s₀).erase x else A s
    (hitCount A T : ℝ) * ((A' s₀).card + 1 : ℝ) ≤
      (hitCount A' T : ℝ) * ((A s₀).card + 1 : ℝ) := by
  intro A'
  let S' := {s : S // s ≠ s₀}
  let validS' : Finset (S' → Option C) :=
    Finset.univ.filter (fun ω' => ∀ s : S', ∀ c, ω' s = some c → c ∈ A s.1)
  let e : (S → Option C) ≃ Option C × (S' → Option C) :=
    { toFun := fun ω => (ω s₀, fun s => ω s.1)
      invFun := fun ⟨y, ω'⟩ s => if h : s = s₀ then y else ω' ⟨s, h⟩
      left_inv := fun ω => by
        funext s
        by_cases h : s = s₀
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨y, ω'⟩ => by
        refine Prod.ext (by simp) ?_
        funext s
        simp only [s.2, ↓reduceDIte]
        exact congrArg (fun u : S' => ω' u) (Subtype.ext rfl) }
  let rem (ω' : S' → Option C) : Finset C :=
    T.filter (fun c => ¬ ∃ s : S', ω' s = some c)
  have hgood_iff : ∀ (B : S → Finset C) (hB : ∀ s : S', B s.1 = A s.1)
      (y : Option C) (ω' : S' → Option C),
      (e.symm (y, ω') ∈ validPart B ∧ ∀ c ∈ T, ∃ s : S, e.symm (y, ω') s = some c) ↔
      ((∀ c, y = some c → c ∈ B s₀) ∧ ω' ∈ validS' ∧
        ∀ c ∈ rem ω', y = some c) := by
    intro B hB y ω'
    simp only [validPart, validS', Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv, ht⟩
      refine ⟨?_, ?_, ?_⟩
      · intro c hy
        have h := hv s₀ c
        dsimp only [e] at h
        exact h (by simpa using hy)
      · intro s c hsc
        have h := hv s.1 c
        dsimp only [e] at h
        rw [← hB s]
        exact h (by simpa [s.2] using hsc)
      · intro c hc
        simp only [rem, Finset.mem_filter] at hc
        obtain ⟨s, hs⟩ := ht c hc.1
        by_cases hss₀ : s = s₀
        · subst hss₀
          simpa [e] using hs
        · exfalso
          apply hc.2
          refine ⟨⟨s, hss₀⟩, ?_⟩
          simpa [e, hss₀] using hs
    · rintro ⟨hy, hv', hrem⟩
      refine ⟨?_, ?_⟩
      · intro s c hsc
        by_cases hss₀ : s = s₀
        · subst hss₀
          apply hy
          simpa [e] using hsc
        · rw [hB ⟨s, hss₀⟩]
          apply hv' ⟨s, hss₀⟩ c
          simpa [e, hss₀] using hsc
      · intro c hcT
        by_cases hex : ∃ s : S', ω' s = some c
        · obtain ⟨s, hs⟩ := hex
          refine ⟨s.1, ?_⟩
          simpa [e, s.2] using hs
        · refine ⟨s₀, ?_⟩
          have heq := hrem c (Finset.mem_filter.mpr ⟨hcT, hex⟩)
          simpa [e] using heq
  let fib (B0 : Finset C) (ω' : S' → Option C) : ℕ :=
    (Finset.univ.filter (fun y : Option C =>
      (∀ c, y = some c → c ∈ B0) ∧ ∀ c ∈ rem ω', y = some c)).card
  have hsum : ∀ (B : S → Finset C) (hB : ∀ s : S', B s.1 = A s.1),
      hitCount B T = ∑ ω' ∈ validS', fib (B s₀) ω' := by
    intro B hB
    have hbij : hitCount B T =
        (Finset.univ.filter (fun p : Option C × (S' → Option C) =>
          (∀ c, p.1 = some c → c ∈ B s₀) ∧ p.2 ∈ validS' ∧ ∀ c ∈ rem p.2, p.1 = some c)).card := by
      refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        rw [← hgood_iff B hB (e ω).1 (e ω).2, e.symm_apply_apply]
        exact hω
      · intro ω₁ _ ω₂ _ heq; exact e.injective heq
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rwa [hgood_iff B hB p.1 p.2]
    rw [hbij]
    have hprod : Finset.univ.filter (fun p : Option C × (S' → Option C) =>
          (∀ c, p.1 = some c → c ∈ B s₀) ∧ p.2 ∈ validS' ∧ ∀ c ∈ rem p.2, p.1 = some c) =
        (validS'.sigma (fun ω' => Finset.univ.filter (fun y : Option C =>
          (∀ c, y = some c → c ∈ B s₀) ∧ ∀ c ∈ rem ω', y = some c))).map
          ⟨fun ⟨ω', y⟩ => (y, ω'), fun ⟨ω₁, y₁⟩ ⟨ω₂, y₂⟩ h => by cases h; rfl⟩ := by
      ext ⟨y, ω'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_sigma]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨ω', y⟩, ⟨h2, h1, h3⟩, rfl⟩
      · rintro ⟨⟨ω₁, y₁⟩, ⟨h1, h2, h3⟩, heq⟩; cases heq; exact ⟨h2, h1, h3⟩
    rw [hprod, Finset.card_map, Finset.card_sigma]
  have hB_A : ∀ s : S', A s.1 = A s.1 := fun _ => rfl
  have hB_A' : ∀ s : S', A' s.1 = A s.1 := fun s => by simp [A', s.2]
  rw [hsum A hB_A, hsum A' hB_A']
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω' _ => ?_
  by_cases h0 : rem ω' = ∅
  · have hfib : ∀ B0 : Finset C, fib B0 ω' = B0.card + 1 := by
      intro B0
      have hset : Finset.univ.filter (fun y : Option C =>
            (∀ c, y = some c → c ∈ B0) ∧ ∀ c ∈ rem ω', y = some c) =
          insert none (B0.image some) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, Finset.notMem_empty,
          IsEmpty.forall_iff, implies_true, and_true, Finset.mem_insert, Finset.mem_image]
        cases y with
        | none => simp
        | some c => simp
      have hnot : none ∉ B0.image some := by simp
      dsimp only [fib]
      rw [hset, Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (Option.some_injective C), add_comm]
    rw [hfib (A s₀), hfib (A' s₀)]
    push_cast
    ring_nf
    exact le_rfl
  · obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have hc₀T : c₀ ∈ T := (Finset.mem_filter.mp hc₀).1
    have hc₀_nex : c₀ ≠ x := fun h => hx (h ▸ hc₀T)
    by_cases h1 : ∀ c ∈ rem ω', c = c₀
    · by_cases hc₀A : c₀ ∈ A s₀
      · have hc₀A' : c₀ ∈ A' s₀ := by
          simp only [A', ↓reduceIte, Finset.mem_erase]
          exact ⟨hc₀_nex, hc₀A⟩
        have hfib1 : ∀ B0 : Finset C, c₀ ∈ B0 → fib B0 ω' = 1 := by
          intro B0 hcB
          dsimp only [fib]
          rw [Finset.card_eq_one]
          refine ⟨some c₀, ?_⟩
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hy⟩; exact hy c₀ hc₀
          · rintro rfl
            refine ⟨fun c hc => ?_, fun c hc => ?_⟩
            · cases hc; exact hcB
            · rw [h1 c hc]
        rw [hfib1 (A s₀) hc₀A, hfib1 (A' s₀) hc₀A']
        push_cast
        have hle : (A' s₀).card ≤ (A s₀).card := by
          simp only [A', ↓reduceIte]
          exact Finset.card_erase_le
        gcongr
      · have hfib0 : fib (A s₀) ω' = 0 := by
          dsimp only [fib]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro y _ ⟨hmem, hy⟩
          exact hc₀A (hmem c₀ (hy c₀ hc₀))
        rw [hfib0]
        simp only [Nat.cast_zero, zero_mul]
        positivity
    · push Not at h1
      obtain ⟨c₁, hc₁, hc₁ne⟩ := h1
      have hfib0 : fib (A s₀) ω' = 0 := by
        dsimp only [fib]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro y _ ⟨_, hy⟩
        have h_eq := (hy c₀ hc₀).symm.trans (hy c₁ hc₁)
        simp only [Option.some.injEq] at h_eq
        exact hc₁ne h_eq.symm
      rw [hfib0]
      simp only [Nat.cast_zero, zero_mul]
      positivity

private lemma hitProb_erase_all {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (A : S → Finset C) (T : Finset C) (x : C) (hx : x ∉ T) :
    ((hitCount A T : ℝ) / ((validPart A).card : ℝ)) ≤
      ((hitCount (fun s => (A s).erase x) T : ℝ) /
        ((validPart (fun s => (A s).erase x)).card : ℝ)) := by
  have hU : ∀ U : Finset S, ∀ A₀ : S → Finset C,
      ((hitCount A₀ T : ℝ) / ((validPart A₀).card : ℝ)) ≤
        ((hitCount (fun s => if s ∈ U then (A₀ s).erase x else A₀ s) T : ℝ) /
          ((validPart (fun s => if s ∈ U then (A₀ s).erase x else A₀ s)).card : ℝ)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro A₀
      simp
    | @insert s₀ U₀ hs₀ ih =>
      intro A₀
      have hstep1 := ih A₀
      let A₁ := fun s : S => if s ∈ U₀ then (A₀ s).erase x else A₀ s
      have hA_eq : (fun s : S => if s ∈ insert s₀ U₀ then (A₀ s).erase x else A₀ s) =
          (fun s : S => if s = s₀ then (A₁ s₀).erase x else A₁ s) := by
        funext s
        by_cases h1 : s = s₀
        · subst h1; simp [A₁, hs₀]
        · simp [A₁, h1]
      rw [hA_eq]
      refine hstep1.trans ?_
      let A₂ := fun s : S => if s = s₀ then (A₁ s₀).erase x else A₁ s
      have hm := hitCount_mono_erase A₁ T x hx s₀
      have hfac : ∀ B : S → Finset C,
          ((validPart B).card : ℝ) =
            ((B s₀).card + 1 : ℝ) *
              (∏ s ∈ (Finset.univ : Finset S).erase s₀, ((B s).card + 1 : ℝ)) := by
        intro B
        rw [validPart_card]
        push_cast
        have hmul := Finset.mul_prod_erase (Finset.univ : Finset S)
          (fun s : S => ((B s).card + 1 : ℝ)) (Finset.mem_univ s₀)
        exact hmul.symm
      let rest := ∏ s ∈ (Finset.univ : Finset S).erase s₀, ((A₁ s).card + 1 : ℝ)
      have hrest_eq : (∏ s ∈ (Finset.univ : Finset S).erase s₀, ((A₂ s).card + 1 : ℝ)) = rest := by
        refine Finset.prod_congr rfl fun s hs => ?_
        have hne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
        simp [A₂, hne]
      have hden1 : 0 < ((A₁ s₀).card + 1 : ℝ) := Nat.cast_add_one_pos _
      have hden2 : 0 < ((A₂ s₀).card + 1 : ℝ) := Nat.cast_add_one_pos _
      have hrest_pos : 0 < rest := Finset.prod_pos fun s _ => Nat.cast_add_one_pos _
      change ((hitCount A₁ T : ℝ) / ((validPart A₁).card : ℝ)) ≤
        ((hitCount A₂ T : ℝ) / ((validPart A₂).card : ℝ))
      rw [hfac A₁, hfac A₂, hrest_eq]
      rw [div_le_div_iff₀ (mul_pos hden1 hrest_pos) (mul_pos hden2 hrest_pos)]
      calc (hitCount A₁ T : ℝ) * (((A₂ s₀).card + 1 : ℝ) * rest)
          = ((hitCount A₁ T : ℝ) * ((A₂ s₀).card + 1 : ℝ)) * rest := by ring
        _ ≤ ((hitCount A₂ T : ℝ) * ((A₁ s₀).card + 1 : ℝ)) * rest :=
            mul_le_mul_of_nonneg_right hm hrest_pos.le
        _ = (hitCount A₂ T : ℝ) * (((A₁ s₀).card + 1 : ℝ) * rest) := by ring
  simpa using hU Finset.univ A

private lemma hitCount_erase_equiv {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (A : S → Finset C) (T : Finset C) (x : C) :
    hitCount (fun s => (A s).erase x) T =
      ((validPart A).filter (fun ω =>
        (∀ s : S, ω s ≠ some x) ∧ ∀ c ∈ T, ∃ s : S, ω s = some c)).card := by
  simp only [hitCount]
  congr 1
  ext ω
  simp only [validPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨hmem, ht⟩
    exact ⟨fun s c hc => (hmem s c hc).2, fun s hs => (hmem s x hs).1 rfl, ht⟩
  · rintro ⟨hmem, hnx, ht⟩
    exact ⟨fun s c hc => ⟨fun hcx => hnx s (hcx ▸ hc), hmem s c hc⟩, ht⟩

private lemma validPart_erase_equiv {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (A : S → Finset C) (x : C) :
    validPart (fun s => (A s).erase x) =
      (validPart A).filter (fun ω => ∀ s : S, ω s ≠ some x) := by
  ext ω
  simp only [validPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · intro h
    exact ⟨fun s c hc => (h s c hc).2, fun s hs => (h s x hs).1 rfl⟩
  · rintro ⟨h, hnx⟩ s c hc
    exact ⟨fun hcx => hnx s (hcx ▸ hc), h s c hc⟩

private lemma hitProb_insert_le {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (A : S → Finset C) (x : C) (T : Finset C) (hx : x ∉ T) :
    let N : ℝ := (validPart A).card
    ((hitCount A (insert x T) : ℝ) / N) ≤
      ((hitCount A {x} : ℝ) / N) * ((hitCount A T : ℝ) / N) := by
  intro N
  let Ω := validPart A
  let ET : Finset (S → Option C) := Ω.filter (fun ω => ∀ c ∈ T, ∃ s : S, ω s = some c)
  let Ex : Finset (S → Option C) := Ω.filter (fun ω => ∃ s : S, ω s = some x)
  let Enx : Finset (S → Option C) := Ω.filter (fun ω => ∀ s : S, ω s ≠ some x)
  have hET_split : ET.card = (ET ∩ Ex).card + (ET ∩ Enx).card := by
    have h1 : ET ∩ Ex = ET.filter (fun ω => ∃ s : S, ω s = some x) := by
      ext ω
      simp only [ET, Ex, Finset.mem_inter, Finset.mem_filter]
      tauto
    have h2 : ET ∩ Enx = ET.filter (fun ω => ¬ ∃ s : S, ω s = some x) := by
      ext ω
      simp only [ET, Enx, Finset.mem_inter, Finset.mem_filter, not_exists]
      tauto
    rw [h1, h2]
    exact (Finset.card_filter_add_card_filter_not (s := ET) (p := fun ω => ∃ s : S, ω s = some x)).symm
  have hEx_Enx : Ex.card + Enx.card = Ω.card := by
    have h2 : Enx = Ω.filter (fun ω => ¬ ∃ s : S, ω s = some x) := by
      ext ω; simp [Enx]
    rw [h2]
    exact Finset.card_filter_add_card_filter_not (s := Ω) (p := fun ω => ∃ s : S, ω s = some x)
  have hETEx : (ET ∩ Ex).card = hitCount A (insert x T) := by
    simp only [hitCount]
    congr 1
    ext ω
    simp only [ET, Ex, Ω, Finset.mem_inter, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
    tauto
  have hEx : Ex.card = hitCount A {x} := by
    simp [hitCount, Ex, Ω]
  have hET : ET.card = hitCount A T := rfl
  have hEnx_eq : Enx = validPart (fun s => (A s).erase x) := (validPart_erase_equiv A x).symm
  have hEnx_pos : 0 < (Enx.card : ℝ) := by
    rw [hEnx_eq]
    exact Nat.cast_pos.mpr (validPart_card_pos _)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (validPart_card_pos A)
  have her := hitProb_erase_all A T x hx
  rw [hitCount_erase_equiv, validPart_erase_equiv] at her
  have hETEnx : ((validPart A).filter (fun ω =>
      (∀ s : S, ω s ≠ some x) ∧ ∀ c ∈ T, ∃ s : S, ω s = some c)).card = (ET ∩ Enx).card := by
    congr 1
    ext ω
    simp only [ET, Enx, Ω, Finset.mem_inter, Finset.mem_filter]
    tauto
  rw [hETEnx, show (validPart A).filter (fun ω => ∀ s : S, ω s ≠ some x) = Enx from rfl] at her
  change (hitCount A T : ℝ) / N ≤ ((ET ∩ Enx).card : ℝ) / (Enx.card : ℝ) at her
  have hmul : (hitCount A T : ℝ) * (Enx.card : ℝ) ≤ ((ET ∩ Enx).card : ℝ) * N :=
    (div_le_div_iff₀ hN_pos hEnx_pos).mp her
  have hsplit_R : (hitCount A T : ℝ) = (hitCount A (insert x T) : ℝ) + ((ET ∩ Enx).card : ℝ) := by
    exact_mod_cast (hET ▸ hETEx ▸ hET_split)
  have hEx_R : (hitCount A {x} : ℝ) + (Enx.card : ℝ) = (Ω.card : ℝ) := by
    exact_mod_cast (hEx ▸ hEx_Enx)
  change (hitCount A {x} : ℝ) + (Enx.card : ℝ) = N at hEx_R
  have hstep : (hitCount A (insert x T) : ℝ) * N ≤ (hitCount A {x} : ℝ) * (hitCount A T : ℝ) := by
    nlinarith
  rw [div_mul_div_comm, div_le_div_iff₀ hN_pos (mul_pos hN_pos hN_pos)]
  nlinarith [mul_le_mul_of_nonneg_right hstep hN_pos.le]

private lemma hitProb_le_prod {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (A : S → Finset C) (T : Finset C) :
    let N : ℝ := (validPart A).card
    ((hitCount A T : ℝ) / N) ≤ ∏ c ∈ T, ((hitCount A {c} : ℝ) / N) := by
  intro N
  induction T using Finset.induction_on with
  | empty =>
    have h0 : hitCount A ∅ = (validPart A).card := by
      simp [hitCount]
    have hN : N ≠ 0 := Nat.cast_ne_zero.mpr (validPart_card_pos A).ne'
    change (hitCount A ∅ : ℝ) / N ≤ 1
    rw [h0]
    exact (div_self hN).le
  | @insert x T₀ hx ih =>
    rw [Finset.prod_insert hx]
    have h1 := hitProb_insert_le A x T₀ hx
    have hnonneg : 0 ≤ (hitCount A {x} : ℝ) / N := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left ih hnonneg)

theorem chernoff_lower_available {S C : Type*} [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C]
    (A : S → Finset C) (ℓ : ℕ) (μ : ℝ)
    (hμ : μ ≤ ∑ c : C,
      (((validPart A).filter (fun ω => ∀ s : S, ω s ≠ some c)).card : ℝ) /
        ((validPart A).card : ℝ)) :
    (((validPart A).filter (fun ω => (availColors ω).card < ℓ)).card : ℝ)
      ≤ Real.exp ((ℓ : ℝ) * Real.log 2 - μ / 2) * ((validPart A).card : ℝ) := by
  let Ω := validPart A
  let N : ℝ := Ω.card
  have hN_pos : 0 < N := Nat.cast_pos.mpr (validPart_card_pos A)
  let p : C → ℝ := fun c =>
    ((Ω.filter (fun ω => ∀ s : S, ω s ≠ some c)).card : ℝ) / N
  let q : C → ℝ := fun c => (hitCount A {c} : ℝ) / N
  have hpq : ∀ c : C, p c + q c = 1 := by
    intro c
    have hsplit : (Ω.filter (fun ω => ∀ s : S, ω s ≠ some c)).card +
        hitCount A {c} = Ω.card := by
      have hc2 : Ω.filter (fun ω => ∀ s : S, ω s ≠ some c) =
          Ω.filter (fun ω => ¬ ∃ s : S, ω s = some c) := by
        ext ω; simp
      have hc1 : hitCount A {c} = (Ω.filter (fun ω => ∃ s : S, ω s = some c)).card := by
        simp [hitCount, Ω]
      rw [hc1, hc2, add_comm]
      exact Finset.card_filter_add_card_filter_not (s := Ω)
        (p := fun ω => ∃ s : S, ω s = some c)
    have hR : ((Ω.filter (fun ω => ∀ s : S, ω s ≠ some c)).card : ℝ) +
        (hitCount A {c} : ℝ) = (Ω.card : ℝ) := by exact_mod_cast hsplit
    simp only [p, q]
    change _ + _ = 1
    rw [← add_div, hR, div_self hN_pos.ne']
  have hsum_eq : ∑ ω ∈ Ω, (2 : ℝ) ^ (blockedColors ω).card =
      ∑ T : Finset C, (hitCount A T : ℝ) := by
    have h1 : ∀ ω : S → Option C, (2 : ℝ) ^ (blockedColors ω).card =
        ∑ T : Finset C, if T ⊆ blockedColors ω then (1 : ℝ) else 0 := by
      intro ω
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hf : Finset.univ.filter (fun T : Finset C => T ⊆ blockedColors ω) =
          (blockedColors ω).powerset := by
        ext T; simp
      rw [hf, Finset.card_powerset]
      norm_cast
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine congrArg Nat.cast (congrArg Finset.card ?_)
    ext ω
    simp [blockedColors, Finset.subset_iff, Ω]
  have hmoment : ∑ ω ∈ Ω, (2 : ℝ) ^ (blockedColors ω).card ≤
      (2 : ℝ) ^ (Fintype.card C) * Real.exp (-μ / 2) * N := by
    have hstep1 : (∑ T : Finset C, (hitCount A T : ℝ)) / N ≤
        ∑ T : Finset C, ∏ c ∈ T, q c := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun T _ => hitProb_le_prod A T
    have hstep2 : ∑ T : Finset C, ∏ c ∈ T, q c = ∏ c : C, (1 + q c) := by
      have hpow : (Finset.univ : Finset (Finset C)) = (Finset.univ : Finset C).powerset := by
        ext T; simp
      rw [hpow, ← Finset.prod_one_add]
    have hstep3 : ∏ c : C, (1 + q c) = (2 : ℝ) ^ (Fintype.card C) * ∏ c : C, (1 - p c / 2) := by
      have hterm : ∀ c : C, 1 + q c = 2 * (1 - p c / 2) := fun c => by linarith [hpq c]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have hstep4 : ∏ c : C, (1 - p c / 2) ≤ Real.exp (-μ / 2) := by
      calc ∏ c : C, (1 - p c / 2)
          ≤ ∏ c : C, Real.exp (-p c / 2) := by
            refine Finset.prod_le_prod (fun c _ => ?_) fun c _ => ?_
            · have hp1 : p c ≤ 1 := by
                have hq0 : 0 ≤ q c := by positivity
                linarith [hpq c]
              linarith
            · linarith [Real.add_one_le_exp (-p c / 2)]
        _ = Real.exp (∑ c : C, (-p c / 2)) := by rw [Real.exp_sum]
        _ ≤ Real.exp (-μ / 2) := by
            apply Real.exp_le_exp.mpr
            rw [← Finset.sum_div, Finset.sum_neg_distrib]
            change -(∑ c : C, p c) / 2 ≤ -μ / 2
            linarith [hμ]
    have hdiv_le : (∑ ω ∈ Ω, (2 : ℝ) ^ (blockedColors ω).card) / N ≤
        (2 : ℝ) ^ (Fintype.card C) * Real.exp (-μ / 2) := by
      rw [hsum_eq]
      calc (∑ T : Finset C, (hitCount A T : ℝ)) / N
          ≤ ∑ T : Finset C, ∏ c ∈ T, q c := hstep1
        _ = (2 : ℝ) ^ (Fintype.card C) * ∏ c : C, (1 - p c / 2) := hstep2.trans hstep3
        _ ≤ (2 : ℝ) ^ (Fintype.card C) * Real.exp (-μ / 2) :=
            mul_le_mul_of_nonneg_left hstep4 (by positivity)
    exact (div_le_iff₀ hN_pos).mp hdiv_le
  have hmarkov : (2 : ℝ) ^ (Fintype.card C - ℓ) *
      ((Ω.filter (fun ω => (availColors ω).card < ℓ)).card : ℝ) ≤
      ∑ ω ∈ Ω, (2 : ℝ) ^ (blockedColors ω).card := by
    calc (2 : ℝ) ^ (Fintype.card C - ℓ) *
          ((Ω.filter (fun ω => (availColors ω).card < ℓ)).card : ℝ)
        = ∑ _ω ∈ Ω.filter (fun ω => (availColors ω).card < ℓ),
            (2 : ℝ) ^ (Fintype.card C - ℓ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ω ∈ Ω.filter (fun ω => (availColors ω).card < ℓ),
            (2 : ℝ) ^ (blockedColors ω).card := by
          refine Finset.sum_le_sum fun ω hω => ?_
          simp only [Finset.mem_filter] at hω
          have hsumc := avail_card_add_blocked_card ω
          have hle : Fintype.card C - ℓ ≤ (blockedColors ω).card := by omega
          exact pow_le_pow_right₀ (by norm_num) hle
      _ ≤ ∑ ω ∈ Ω, (2 : ℝ) ^ (blockedColors ω).card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  rcases le_or_gt ℓ (Fintype.card C) with hℓC | hCℓ
  · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card C - ℓ) := by positivity
    have h1 := hmarkov.trans hmoment
    have hr : (2 : ℝ) ^ (Fintype.card C) =
        (2 : ℝ) ^ (Fintype.card C - ℓ) * (2 : ℝ) ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel hℓC]
    rw [hr] at h1
    have h2 : ((Ω.filter (fun ω => (availColors ω).card < ℓ)).card : ℝ) ≤
        (2 : ℝ) ^ ℓ * Real.exp (-μ / 2) * N := by
      have h1' : (2 : ℝ) ^ (Fintype.card C - ℓ) *
          ((Ω.filter (fun ω => (availColors ω).card < ℓ)).card : ℝ) ≤
          (2 : ℝ) ^ (Fintype.card C - ℓ) * ((2 : ℝ) ^ ℓ * Real.exp (-μ / 2) * N) := by
        linarith
      exact le_of_mul_le_mul_left h1' hpow_pos
    have hpow2 : (2 : ℝ) ^ ℓ = Real.exp ((ℓ : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [hpow2, ← Real.exp_add] at h2
    have harg : (ℓ : ℝ) * Real.log 2 + -μ / 2 = (ℓ : ℝ) * Real.log 2 - μ / 2 := by ring
    rwa [harg] at h2
  · have hcard0 : (Ω.filter (fun ω => (availColors ω).card < ℓ)).card ≤ Ω.card :=
      Finset.card_filter_le Ω _
    have hμ_le : μ ≤ (Fintype.card C : ℝ) := by
      calc μ ≤ ∑ c : C, p c := hμ
        _ ≤ ∑ _c : C, (1 : ℝ) := Finset.sum_le_sum fun c _ => by
            have hq0 : 0 ≤ q c := by positivity
            linarith [hpq c]
        _ = (Fintype.card C : ℝ) := by simp
    have harg : 0 ≤ (ℓ : ℝ) * Real.log 2 - μ / 2 := by
      have hC_lt : (Fintype.card C : ℝ) < (ℓ : ℝ) := by exact_mod_cast hCℓ
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card C)]
    have hexp_ge : 1 ≤ Real.exp ((ℓ : ℝ) * Real.log 2 - μ / 2) :=
      Real.one_le_exp harg
    have hcard0R : ((Ω.filter (fun ω => (availColors ω).card < ℓ)).card : ℝ) ≤ (Ω.card : ℝ) := by
      exact_mod_cast hcard0
    change ((Ω.filter (fun ω => (availColors ω).card < ℓ)).card : ℝ) ≤ N at hcard0R
    calc ((Ω.filter (fun ω => (availColors ω).card < ℓ)).card : ℝ)
        ≤ N := hcard0R
      _ = 1 * N := (one_mul N).symm
      _ ≤ Real.exp ((ℓ : ℝ) * Real.log 2 - μ / 2) * N :=
          mul_le_mul_of_nonneg_right hexp_ge hN_pos.le

end Concentration

section Molloy

private lemma molloy_params_exists (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀,
      let k := Nat.ceil ((1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ))
      let ℓ := Nat.floor ((Δ : ℝ) ^ (δ / 3))
      16 ≤ Δ ∧ 4 ≤ ℓ ∧ 1 ≤ k ∧ 32 * (k : ℝ) ≤ (Δ : ℝ) ∧
        2 * (ℓ : ℝ) ≤ (k : ℝ) * Real.exp (-(Δ : ℝ) / (k : ℝ)) ∧
        Real.exp ((ℓ : ℝ) * Real.log 2 - (ℓ : ℝ)) ≤ 1 / (32 * (Δ : ℝ) ^ 3) ∧
        Real.exp (4 * Real.log (Δ : ℝ) - Real.log 2 * ((ℓ : ℝ) / 32)) ≤ 1 / (Δ : ℝ) ^ 4 := by
  have h1 : ∀ᶠ x : ℝ in atTop, 64 ≤ x := eventually_ge_atTop 64
  have hlog : ∀ᶠ x : ℝ in atTop, 128 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 128)
  have ho6 : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1 / 2 : ℝ) * ‖x ^ (δ / 6)‖ :=
    (isLittleO_log_rpow_atTop (by positivity : 0 < δ / 6)).bound (by norm_num)
  have ho3a : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1 / 48 : ℝ) * ‖x ^ (δ / 3)‖ :=
    (isLittleO_log_rpow_atTop (by positivity : 0 < δ / 3)).bound (by norm_num)
  have ho3b : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (Real.log 2 / 512 : ℝ) * ‖x ^ (δ / 3)‖ :=
    (isLittleO_log_rpow_atTop (by positivity : 0 < δ / 3)).bound
      (by have := Real.log_two_gt_d9; positivity)
  have hbig : ∀ᶠ x : ℝ in atTop, 100 ≤ x ^ (δ / 3) :=
    (tendsto_rpow_atTop (by positivity : 0 < δ / 3)).eventually (eventually_ge_atTop 100)
  have hevR : ∀ᶠ x : ℝ in atTop,
      64 ≤ x ∧ 128 ≤ Real.log x ∧ 100 ≤ x ^ (δ / 3) ∧
        Real.log x ≤ (1 / 2) * x ^ (δ / 6) ∧
        Real.log x ≤ (1 / 48) * x ^ (δ / 3) ∧
        Real.log x ≤ (Real.log 2 / 512) * x ^ (δ / 3) := by
    filter_upwards [h1, hlog, hbig, ho6, ho3a, ho3b] with x hx1 hx2 hx4 h6 h3a h3b
    have hlognn : 0 ≤ Real.log x := by linarith
    have hp6 : 0 ≤ x ^ (δ / 6) := Real.rpow_nonneg (by linarith) _
    have hp3 : 0 ≤ x ^ (δ / 3) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hlognn, Real.norm_of_nonneg hp6] at h6
    rw [Real.norm_of_nonneg hlognn, Real.norm_of_nonneg hp3] at h3a h3b
    exact ⟨hx1, hx2, hx4, h6, h3a, h3b⟩
  have hevN : ∀ᶠ Δ : ℕ in atTop,
      64 ≤ (Δ : ℝ) ∧ 128 ≤ Real.log (Δ : ℝ) ∧
        100 ≤ (Δ : ℝ) ^ (δ / 3) ∧
        Real.log (Δ : ℝ) ≤ (1 / 2) * (Δ : ℝ) ^ (δ / 6) ∧
        Real.log (Δ : ℝ) ≤ (1 / 48) * (Δ : ℝ) ^ (δ / 3) ∧
        Real.log (Δ : ℝ) ≤ (Real.log 2 / 512) * (Δ : ℝ) ^ (δ / 3) :=
    tendsto_natCast_atTop_atTop.eventually hevR
  rw [Filter.eventually_atTop] at hevN
  obtain ⟨Δ₀, hΔ₀⟩ := hevN
  refine ⟨Δ₀, fun Δ hΔ => ?_⟩
  obtain ⟨hx64, hlog128, hxpow100, hlog6, hlog3a, hlog3b⟩ := hΔ₀ Δ hΔ
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by linarith
  have hlogpos : 0 < Real.log (Δ : ℝ) := by linarith
  dsimp only
  set k := Nat.ceil ((1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ))
  set ℓ := Nat.floor ((Δ : ℝ) ^ (δ / 3))
  have hk_ge : (1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < (1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge
  have hk1 : 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hk_pos)
  have hk32 : 32 * (k : ℝ) ≤ (Δ : ℝ) := by
    have h1d : 1 + δ ≤ 2 := by linarith
    have hnum : (1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ) ≤ 2 * (Δ : ℝ) / 128 := by
      calc (1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ)
          ≤ 2 * (Δ : ℝ) / Real.log (Δ : ℝ) := by gcongr
        _ ≤ 2 * (Δ : ℝ) / 128 := by gcongr
    linarith
  have hℓ_le : (ℓ : ℝ) ≤ (Δ : ℝ) ^ (δ / 3) := Nat.floor_le (Real.rpow_nonneg hΔpos.le _)
  have hℓ_gt : (Δ : ℝ) ^ (δ / 3) - 1 < (ℓ : ℝ) := Nat.sub_one_lt_floor _
  have hℓ_half : (Δ : ℝ) ^ (δ / 3) ≤ 2 * (ℓ : ℝ) := by linarith
  have hℓ4 : 4 ≤ ℓ := by
    exact_mod_cast (by linarith : (4 : ℝ) ≤ (ℓ : ℝ))
  have hexp_k : 2 * (ℓ : ℝ) ≤ (k : ℝ) * Real.exp (-(Δ : ℝ) / (k : ℝ)) := by
    have h1 : (Δ : ℝ) / (k : ℝ) ≤ Real.log (Δ : ℝ) / (1 + δ) := by
      rw [div_le_div_iff₀ hk_pos (by linarith)]
      have h2 := (div_le_iff₀ hlogpos).mp hk_ge
      nlinarith
    have hΔk : -(Real.log (Δ : ℝ) / (1 + δ)) ≤ -(Δ : ℝ) / (k : ℝ) := by
      rw [neg_div]
      exact neg_le_neg h1
    have hrpow_eq : Real.exp (-(Real.log (Δ : ℝ) / (1 + δ))) = (Δ : ℝ) ^ (-(1 / (1 + δ))) := by
      rw [Real.rpow_def_of_pos hΔpos]
      congr 1
      ring
    have hexp_ge : (Δ : ℝ) ^ (-(1 / (1 + δ))) ≤ Real.exp (-(Δ : ℝ) / (k : ℝ)) := by
      rw [← hrpow_eq]
      exact Real.exp_le_exp.mpr hΔk
    have hprod_ge : ((1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ)) * (Δ : ℝ) ^ (-(1 / (1 + δ))) ≤
        (k : ℝ) * Real.exp (-(Δ : ℝ) / (k : ℝ)) :=
      mul_le_mul hk_ge hexp_ge (Real.rpow_nonneg hΔpos.le _) hk_pos.le
    have hpow_comb : (Δ : ℝ) * (Δ : ℝ) ^ (-(1 / (1 + δ))) = (Δ : ℝ) ^ (δ / (1 + δ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (Δ : ℝ)]
      rw [← Real.rpow_add hΔpos]
      congr 1
      field_simp
      ring
    have hexp_split : (Δ : ℝ) ^ (δ / 3) * (Δ : ℝ) ^ (δ / 6) ≤ (Δ : ℝ) ^ (δ / (1 + δ)) := by
      rw [← Real.rpow_add hΔpos]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      have h1d : 1 + δ ≤ 2 := by linarith
      rw [add_comm]
      calc δ / 6 + δ / 3 = δ / 2 := by ring
        _ ≤ δ / (1 + δ) := by gcongr
    have hlhs : 2 * (Δ : ℝ) ^ (δ / 3) ≤
        ((1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ)) * (Δ : ℝ) ^ (-(1 / (1 + δ))) := by
      have h1' : ((1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ)) * (Δ : ℝ) ^ (-(1 / (1 + δ))) =
          (1 + δ) * ((Δ : ℝ) ^ (δ / (1 + δ)) / Real.log (Δ : ℝ)) := by
        rw [← hpow_comb]; ring
      rw [h1']
      have h3 : 2 * (Δ : ℝ) ^ (δ / 3) ≤ (Δ : ℝ) ^ (δ / (1 + δ)) / Real.log (Δ : ℝ) := by
        rw [le_div_iff₀ hlogpos]
        calc 2 * (Δ : ℝ) ^ (δ / 3) * Real.log (Δ : ℝ)
            = (2 * Real.log (Δ : ℝ)) * (Δ : ℝ) ^ (δ / 3) := by ring
          _ ≤ (Δ : ℝ) ^ (δ / 6) * (Δ : ℝ) ^ (δ / 3) := by
              gcongr; linarith
          _ = (Δ : ℝ) ^ (δ / 3) * (Δ : ℝ) ^ (δ / 6) := by ring
          _ ≤ (Δ : ℝ) ^ (δ / (1 + δ)) := hexp_split
      have h4 : (Δ : ℝ) ^ (δ / (1 + δ)) / Real.log (Δ : ℝ) ≤
          (1 + δ) * ((Δ : ℝ) ^ (δ / (1 + δ)) / Real.log (Δ : ℝ)) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact h3.trans h4
    have hℓ_bound : 2 * (ℓ : ℝ) ≤ 2 * (Δ : ℝ) ^ (δ / 3) := by linarith
    exact hℓ_bound.trans (hlhs.trans hprod_ge)
  have hexp_a : Real.exp ((ℓ : ℝ) * Real.log 2 - (ℓ : ℝ)) ≤ 1 / (32 * (Δ : ℝ) ^ 3) := by
    have hlog2 : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
    have hlog32 : Real.log 32 ≤ 4 := by
      have h32 : (32 : ℝ) ≤ Real.exp 4 := by
        have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [he4]
        have hpow : (2.71 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) he 4
        have hnum32 : (32 : ℝ) ≤ (2.71 : ℝ) ^ 4 := by norm_num
        exact hnum32.trans hpow
      calc Real.log 32 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h32
        _ = 4 := Real.log_exp 4
    have h12 : Real.log 32 + 3 * Real.log (Δ : ℝ) ≤ (1 / 4 : ℝ) * (ℓ : ℝ) := by
      calc Real.log 32 + 3 * Real.log (Δ : ℝ)
          ≤ 4 + 3 * Real.log (Δ : ℝ) := by linarith
        _ ≤ 6 * Real.log (Δ : ℝ) := by linarith
        _ ≤ (1 / 8 : ℝ) * (Δ : ℝ) ^ (δ / 3) := by linarith
        _ ≤ (1 / 4 : ℝ) * (ℓ : ℝ) := by linarith
    have harg : (ℓ : ℝ) * Real.log 2 - (ℓ : ℝ) ≤ Real.log (1 / (32 * (Δ : ℝ) ^ 3)) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc Real.exp ((ℓ : ℝ) * Real.log 2 - (ℓ : ℝ))
        ≤ Real.exp (Real.log (1 / (32 * (Δ : ℝ) ^ 3))) := Real.exp_le_exp.mpr harg
      _ = 1 / (32 * (Δ : ℝ) ^ 3) := Real.exp_log (by positivity)
  have hexp_b : Real.exp (4 * Real.log (Δ : ℝ) - Real.log 2 * ((ℓ : ℝ) / 32)) ≤ 1 / (Δ : ℝ) ^ 4 := by
    have h8 : 8 * Real.log (Δ : ℝ) ≤ Real.log 2 * ((ℓ : ℝ) / 32) := by
      calc 8 * Real.log (Δ : ℝ)
          ≤ (Real.log 2 / 64) * (Δ : ℝ) ^ (δ / 3) := by linarith
        _ ≤ (Real.log 2 / 64) * (2 * (ℓ : ℝ)) := by gcongr
        _ = Real.log 2 * ((ℓ : ℝ) / 32) := by ring
    have harg : 4 * Real.log (Δ : ℝ) - Real.log 2 * ((ℓ : ℝ) / 32) ≤ Real.log (1 / (Δ : ℝ) ^ 4) := by
      rw [one_div, Real.log_inv, Real.log_pow]
      push_cast
      linarith
    calc Real.exp (4 * Real.log (Δ : ℝ) - Real.log 2 * ((ℓ : ℝ) / 32))
        ≤ Real.exp (Real.log (1 / (Δ : ℝ) ^ 4)) := Real.exp_le_exp.mpr harg
      _ = 1 / (Δ : ℝ) ^ 4 := Real.exp_log (by positivity)
  refine ⟨by exact_mod_cast (by linarith : (16 : ℝ) ≤ (Δ : ℝ)), hℓ4, hk1, hk32, hexp_k, hexp_a, hexp_b⟩

private abbrev PartialColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) : Type _ :=
  {f : V → Option (Fin k) // ∀ (u v : V) (c : Fin k), G.Adj u v → f u = some c → f v ≠ some c}

private instance {V : Type*} (G : SimpleGraph V) (k : ℕ) : Nonempty (PartialColoring G k) :=
  ⟨⟨fun _ => none, fun _ _ _ _ h => by simp at h⟩⟩

private def remList {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (f : PartialColoring G k) (u : V) : Finset (Fin k) :=
  Finset.univ.filter (fun c : Fin k => ∀ w : V, G.Adj u w → f.1 w ≠ some c)

private def partialColorDeg {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (f : PartialColoring G k) (u : V) (c : Fin k) : ℕ :=
  (Finset.univ.filter (fun w : V => G.Adj u w ∧ f.1 w = none ∧ c ∈ remList f w)).card

private def badEvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k ℓ : ℕ) (u : V) :
    Finset (PartialColoring G k) :=
  Finset.univ.filter (fun f => f.1 u = none ∧
    ((remList f u).card < ℓ ∨ ∃ c ∈ remList f u, ℓ / 32 < partialColorDeg f u c))

private def nbhd1 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Finset V :=
  Finset.univ.filter (fun v => G.Adj u v)

private def molloyGamma {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  let N1 := nbhd1 G u
  let N2 := N1.biUnion (nbhd1 G)
  let N3 := N2.biUnion (nbhd1 G)
  (N1 ∪ N2 ∪ N3).erase u

private lemma molloyGamma_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : V, (nbhd1 G v).card ≤ Δ) (u : V) :
    (molloyGamma G u).card ≤ 3 * Δ ^ 3 := by
  dsimp only [molloyGamma]
  set N1 := nbhd1 G u
  set N2 := N1.biUnion (nbhd1 G)
  set N3 := N2.biUnion (nbhd1 G)
  have h1 : N1.card ≤ Δ := hdeg u
  have h2 : N2.card ≤ Δ ^ 2 := by
    calc N2.card ≤ ∑ v ∈ N1, (nbhd1 G v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ N1, Δ := Finset.sum_le_sum fun v _ => hdeg v
      _ = N1.card * Δ := Finset.sum_const_nat (fun _ _ => rfl)
      _ ≤ Δ * Δ := Nat.mul_le_mul_right Δ h1
      _ = Δ ^ 2 := by ring
  have h3 : N3.card ≤ Δ ^ 3 := by
    calc N3.card ≤ ∑ v ∈ N2, (nbhd1 G v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ N2, Δ := Finset.sum_le_sum fun v _ => hdeg v
      _ = N2.card * Δ := Finset.sum_const_nat (fun _ _ => rfl)
      _ ≤ Δ ^ 2 * Δ := Nat.mul_le_mul_right Δ h2
      _ = Δ ^ 3 := by ring
  have hΔ2 : Δ ≤ Δ ^ 2 := Nat.le_self_pow (by norm_num) Δ
  have hΔ3 : Δ ^ 2 ≤ Δ ^ 3 := by nlinarith
  calc ((N1 ∪ N2 ∪ N3).erase u).card
      ≤ (N1 ∪ N2 ∪ N3).card := Finset.card_erase_le
    _ ≤ (N1 ∪ N2).card + N3.card := Finset.card_union_le _ _
    _ ≤ N1.card + N2.card + N3.card := by linarith [Finset.card_union_le N1 N2]
    _ ≤ Δ + Δ ^ 2 + Δ ^ 3 := by linarith
    _ ≤ 3 * Δ ^ 3 := by linarith

private lemma mem_badEvent_congr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k ℓ : ℕ) (u v : V)
    (hvu : v ≠ u) (hvΓ : v ∉ molloyGamma G u)
    (f₁ f₂ : PartialColoring G k)
    (hout : ∀ w : V, ¬ G.Adj u w → f₁.1 w = f₂.1 w) :
    f₁ ∈ badEvent G k ℓ v ↔ f₂ ∈ badEvent G k ℓ v := by
  have h_not_adj_u_v : ¬ G.Adj u v := by
    intro hadj
    apply hvΓ
    simp only [molloyGamma, nbhd1, Finset.mem_erase, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨hvu, Or.inl (Or.inl hadj)⟩
  have h_not_dist1 : ∀ w : V, G.Adj v w → ¬ G.Adj u w := by
    intro w hvw huw
    apply hvΓ
    simp only [molloyGamma, nbhd1, Finset.mem_erase, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hvu, Or.inl (Or.inr ⟨w, huw, hvw.symm⟩)⟩
  have h_not_dist2 : ∀ w z : V, G.Adj v w → G.Adj w z → ¬ G.Adj u z := by
    intro w z hvw hwz huz
    apply hvΓ
    simp only [molloyGamma, nbhd1, Finset.mem_erase, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hvu, Or.inr ⟨w, ⟨z, huz, hwz.symm⟩, hvw.symm⟩⟩
  have hrem_v : remList f₁ v = remList f₂ v := by
    ext c
    simp only [remList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h w hvw; rw [← hout w (h_not_dist1 w hvw)]; exact h w hvw
    · intro h w hvw; rw [hout w (h_not_dist1 w hvw)]; exact h w hvw
  have hdeg_v : ∀ c, partialColorDeg f₁ v c = partialColorDeg f₂ v c := by
    intro c
    simp only [partialColorDeg]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hvw : G.Adj v w
    · have huw : ¬ G.Adj u w := h_not_dist1 w hvw
      have hrem_w : remList f₁ w = remList f₂ w := by
        ext c'
        simp only [remList, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h z hwz; rw [← hout z (h_not_dist2 w z hvw hwz)]; exact h z hwz
        · intro h z hwz; rw [hout z (h_not_dist2 w z hvw hwz)]; exact h z hwz
      simp [hvw, hout w huw, hrem_w]
    · simp [hvw]
  simp only [badEvent, Finset.mem_filter, Finset.mem_univ, true_and, hout v h_not_adj_u_v,
    hrem_v, hdeg_v]

private lemma validPart_split_card {S C : Type*} [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C]
    (A : S → Finset C) (P : S → Prop) [DecidablePred P]
    (Q : (S → Option C) → Prop) [DecidablePred Q]
    (Q₁ : ({s : S // P s} → Option C) → Prop) [DecidablePred Q₁]
    (hQ : ∀ ω : S → Option C, Q ω ↔ Q₁ (fun s => ω s.1)) :
    ((validPart A).filter Q).card =
      ((validPart (fun s : {s : S // P s} => A s.1)).filter Q₁).card *
        (validPart (fun s : {s : S // ¬ P s} => A s.1)).card := by
  let S₁ := {s : S // P s}
  let S₂ := {s : S // ¬ P s}
  let e : (S → Option C) ≃ (S₁ → Option C) × (S₂ → Option C) :=
    { toFun := fun ω => (fun s => ω s.1, fun s => ω s.1)
      invFun := fun ⟨ω₁, ω₂⟩ s => if h : P s then ω₁ ⟨s, h⟩ else ω₂ ⟨s, h⟩
      left_inv := fun ω => by
        funext s; by_cases h : P s <;> simp [h]
      right_inv := fun ⟨ω₁, ω₂⟩ => by
        refine Prod.ext ?_ ?_
        · funext ⟨s, hs⟩; simp [hs]
        · funext ⟨s, hs⟩; simp [hs] }
  let A₁ := fun s : S₁ => A s.1
  let A₂ := fun s : S₂ => A s.1
  have hiff : ∀ ω : S → Option C, ω ∈ (validPart A).filter Q ↔
      (e ω).1 ∈ (validPart A₁).filter Q₁ ∧ (e ω).2 ∈ validPart A₂ := by
    intro ω
    simp only [Finset.mem_filter, validPart, Finset.mem_univ, true_and, e, hQ]
    constructor
    · rintro ⟨hv, hq⟩
      exact ⟨⟨fun s c hsc => hv s.1 c hsc, hq⟩, fun s c hsc => hv s.1 c hsc⟩
    · rintro ⟨⟨hv1, hq⟩, hv2⟩
      refine ⟨fun s c hsc => ?_, hq⟩
      by_cases h : P s
      · exact hv1 ⟨s, h⟩ c hsc
      · exact hv2 ⟨s, h⟩ c hsc
  have h1 : ((validPart A).filter Q).card =
      (((validPart A₁).filter Q₁) ×ˢ (validPart A₂)).card := by
    refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
    · intro ω hω
      rw [Finset.mem_product]
      exact (hiff ω).mp hω
    · intro ω₁ _ ω₂ _ heq; exact e.injective heq
    · intro p hp
      rw [Finset.mem_product] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      rw [hiff, e.apply_symm_apply]
      exact hp
  rw [h1, Finset.card_product]

private lemma molloy_prob_c {S : Type*} [Fintype S] [DecidableEq S] {k : ℕ}
    (A : S → Finset (Fin k)) (c : Fin k) :
    (((validPart A).filter (fun ω => ∀ v : S, ω v ≠ some c)).card : ℝ) /
      ((validPart A).card : ℝ) =
    ∏ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
      ((A v).card : ℝ) / ((A v).card + 1 : ℝ) := by
  rw [← validPart_erase_equiv A c, validPart_card, validPart_card]
  push_cast
  have hterm : ∀ s : S, (((A s).erase c).card + 1 : ℝ) =
      (if c ∈ A s then ((A s).card : ℝ) else ((A s).card + 1 : ℝ)) := by
    intro s
    by_cases hcs : c ∈ A s
    · simp only [hcs, ↓reduceIte]
      have h1 : 1 ≤ (A s).card := Finset.card_pos.mpr ⟨c, hcs⟩
      rw [Finset.card_erase_of_mem hcs]
      have hnat : (A s).card - 1 + 1 = (A s).card := Nat.sub_add_cancel h1
      exact_mod_cast hnat
    · simp only [hcs, ↓reduceIte, Finset.erase_eq_of_notMem hcs]
  simp_rw [hterm]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset S) (fun v => c ∈ A v)]
  have h1 : ∏ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
        (if c ∈ A v then ((A v).card : ℝ) else ((A v).card + 1 : ℝ)) =
      ∏ v ∈ Finset.univ.filter (fun v : S => c ∈ A v), ((A v).card : ℝ) := by
    refine Finset.prod_congr rfl fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp [hv]
  have h2 : ∏ v ∈ Finset.univ.filter (fun v : S => ¬ c ∈ A v),
        (if c ∈ A v then ((A v).card : ℝ) else ((A v).card + 1 : ℝ)) =
      ∏ v ∈ Finset.univ.filter (fun v : S => ¬ c ∈ A v), (((A v).card : ℝ) + 1) := by
    refine Finset.prod_congr rfl fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp [hv]
  have hden : ∏ s : S, (((A s).card : ℝ) + 1) =
      (∏ v ∈ Finset.univ.filter (fun v : S => c ∈ A v), (((A v).card : ℝ) + 1)) *
        (∏ v ∈ Finset.univ.filter (fun v : S => ¬ c ∈ A v), (((A v).card : ℝ) + 1)) :=
    (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset S) (fun v => c ∈ A v)
      (fun v => ((A v).card : ℝ) + 1)).symm
  rw [h1, h2, hden]
  have hden2 : 0 < ∏ v ∈ Finset.univ.filter (fun v : S => ¬ c ∈ A v), (((A v).card : ℝ) + 1) :=
    Finset.prod_pos fun _ _ => Nat.cast_add_one_pos _
  rw [mul_div_mul_right _ _ hden2.ne', Finset.prod_div_distrib]

private lemma molloy_badA_bound {S : Type*} [Fintype S] [DecidableEq S] {Δ k ℓ : ℕ}
    (A : S → Finset (Fin k))
    (hS_le : Fintype.card S ≤ Δ) (hk1 : 1 ≤ k)
    (hexp_k : 2 * (ℓ : ℝ) ≤ (k : ℝ) * Real.exp (-(Δ : ℝ) / (k : ℝ)))
    (hexp_a : Real.exp ((ℓ : ℝ) * Real.log 2 - (ℓ : ℝ)) ≤ 1 / (32 * (Δ : ℝ) ^ 3)) :
    (((validPart A).filter (fun ω => (availColors ω).card < ℓ)).card : ℝ) ≤
      (1 / (32 * (Δ : ℝ) ^ 3)) * ((validPart A).card : ℝ) := by
  have hpc_ge : ∀ c : Fin k,
      Real.exp (- ∑ v ∈ Finset.univ.filter (fun v : S => c ∈ A v), (1 : ℝ) / ((A v).card : ℝ)) ≤
      (((validPart A).filter (fun ω => ∀ v : S, ω v ≠ some c)).card : ℝ) /
        ((validPart A).card : ℝ) := by
    intro c
    rw [molloy_prob_c A c, Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun v hv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hcard1 : (0 : ℝ) < ((A v).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c, hv⟩)
    have hle_exp : 1 + 1 / ((A v).card : ℝ) ≤ Real.exp (1 / ((A v).card : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / ((A v).card : ℝ))]
    have hinv : (Real.exp (1 / ((A v).card : ℝ)))⁻¹ ≤ (1 + 1 / ((A v).card : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hle_exp
    have heq_m : (1 + 1 / ((A v).card : ℝ))⁻¹ = ((A v).card : ℝ) / ((A v).card + 1 : ℝ) := by
      field_simp
    rwa [← heq_m]
  have hsum_dc : ∑ c : Fin k, ∑ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
      (1 : ℝ) / ((A v).card : ℝ) ≤ (Δ : ℝ) := by
    have hswap : (∑ c : Fin k, ∑ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
          (1 : ℝ) / ((A v).card : ℝ)) =
        ∑ v : S, ∑ _c ∈ A v, (1 : ℝ) / ((A v).card : ℝ) := by
      have h1 : ∀ c : Fin k, ∑ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
            (1 : ℝ) / ((A v).card : ℝ) =
          ∑ v : S, if c ∈ A v then (1 : ℝ) / ((A v).card : ℝ) else 0 := by
        intro c; rw [← Finset.sum_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext c; simp
    rw [hswap]
    calc ∑ v : S, ∑ _c ∈ A v, (1 : ℝ) / ((A v).card : ℝ)
        ≤ ∑ _v : S, (1 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          by_cases h0 : (A v).card = 0
          · simp [h0]
          · have hpos : (0 : ℝ) < ((A v).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
            rw [mul_one_div, div_self hpos.ne']
      _ = (Fintype.card S : ℝ) := by simp
      _ ≤ (Δ : ℝ) := by exact_mod_cast hS_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hjensen : Real.exp (-(Δ : ℝ) / (k : ℝ)) ≤
      (1 / (k : ℝ)) * ∑ c : Fin k,
        Real.exp (- ∑ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
          (1 : ℝ) / ((A v).card : ℝ)) := by
    have hconv := convexOn_exp.map_sum_le
      (t := (Finset.univ : Finset (Fin k)))
      (w := fun _ => (1 : ℝ) / (k : ℝ))
      (p := fun c => - ∑ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
        (1 : ℝ) / ((A v).card : ℝ))
      (fun _ _ => by positivity)
      (by simp [hk_pos.ne'])
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    have harg_le : -(Δ : ℝ) / (k : ℝ) ≤ (1 / (k : ℝ)) *
        ∑ c : Fin k, - ∑ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
          (1 : ℝ) / ((A v).card : ℝ) := by
      rw [Finset.sum_neg_distrib]
      have : (1 / (k : ℝ)) * -∑ c : Fin k,
          ∑ v ∈ Finset.univ.filter (fun v : S => c ∈ A v), (1 : ℝ) / ((A v).card : ℝ) =
          -(∑ c : Fin k, ∑ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
            (1 : ℝ) / ((A v).card : ℝ)) / (k : ℝ) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (neg_le_neg hsum_dc) hk_pos.le
    exact (Real.exp_le_exp.mpr harg_le).trans hconv
  have hμ_ge : 2 * (ℓ : ℝ) ≤ ∑ c : Fin k,
      (((validPart A).filter (fun ω => ∀ v : S, ω v ≠ some c)).card : ℝ) /
        ((validPart A).card : ℝ) := by
    have h1 : (k : ℝ) * Real.exp (-(Δ : ℝ) / (k : ℝ)) ≤
        ∑ c : Fin k, Real.exp (- ∑ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
          (1 : ℝ) / ((A v).card : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hjensen hk_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hk_pos.ne', one_mul] at this
    exact hexp_k.trans (h1.trans (Finset.sum_le_sum fun c _ => hpc_ge c))
  have hch := chernoff_lower_available A ℓ (2 * (ℓ : ℝ)) hμ_ge
  have harg_eq : (ℓ : ℝ) * Real.log 2 - (2 * (ℓ : ℝ)) / 2 = (ℓ : ℝ) * Real.log 2 - (ℓ : ℝ) := by ring
  rw [harg_eq] at hch
  exact hch.trans (mul_le_mul_of_nonneg_right hexp_a (Nat.cast_nonneg _))

private lemma molloy_badB_bound {S : Type*} [Fintype S] [DecidableEq S] {Δ k ℓ : ℕ}
    (A : S → Finset (Fin k))
    (hΔpos : (0 : ℝ) < (Δ : ℝ))
    (hk32 : 32 * (k : ℝ) ≤ (Δ : ℝ))
    (hexp_b : Real.exp (4 * Real.log (Δ : ℝ) - Real.log 2 * ((ℓ : ℝ) / 32)) ≤ 1 / (Δ : ℝ) ^ 4) :
    (((validPart A).filter (fun ω => ∃ c : Fin k, c ∈ availColors ω ∧
        ℓ / 32 < (Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card)).card : ℝ) ≤
      (1 / (32 * (Δ : ℝ) ^ 3)) * ((validPart A).card : ℝ) := by
  let badB := (validPart A).filter (fun ω => ∃ c : Fin k, c ∈ availColors ω ∧
    ℓ / 32 < (Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card)
  change (badB.card : ℝ) ≤ _
  have hbadB_sub : badB ⊆ Finset.univ.biUnion (fun c : Fin k =>
      (validPart A).filter (fun ω => (∀ v : S, ω v ≠ some c) ∧
        ℓ / 32 < (Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card)) := by
    intro ω hω
    simp only [badB, Finset.mem_filter] at hω
    rcases hω.2 with ⟨c, hc, hdeg_c⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨c, hω.1, ?_, hdeg_c⟩
    simp only [availColors, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact hc
  have hcard_union : (badB.card : ℝ) ≤ ∑ c : Fin k,
      (((validPart A).filter (fun ω => (∀ v : S, ω v ≠ some c) ∧
        ℓ / 32 < (Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card)).card : ℝ) := by
    have hnat := (Finset.card_le_card hbadB_sub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hper_c : ∀ c : Fin k,
      (((validPart A).filter (fun ω => (∀ v : S, ω v ≠ some c) ∧
        ℓ / 32 < (Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card)).card : ℝ) ≤
        (1 / (Δ : ℝ) ^ 4) * ((validPart A).card : ℝ) := by
    intro c
    let S₁ := {v : S // c ∈ A v}
    let A₁ : S₁ → Finset (Fin k) := fun v => A v.1
    let μc := ∑ v : S₁, (1 : ℝ) / ((A₁ v).card + 1 : ℝ)
    by_cases hμ : 4 * Real.log (Δ : ℝ) < μc
    · have hsub : (validPart A).filter (fun ω => (∀ v : S, ω v ≠ some c) ∧
          ℓ / 32 < (Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card) ⊆
          (validPart A).filter (fun ω => ∀ v : S, ω v ≠ some c) := by
        intro ω hω
        simp only [Finset.mem_filter] at hω ⊢
        exact ⟨hω.1, hω.2.1⟩
      have hle1 : (((validPart A).filter (fun ω => (∀ v : S, ω v ≠ some c) ∧
          ℓ / 32 < (Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card)).card : ℝ) ≤
          (((validPart A).filter (fun ω => ∀ v : S, ω v ≠ some c)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hVpos : (0 : ℝ) < ((validPart A).card : ℝ) :=
        Nat.cast_pos.mpr (validPart_card_pos A)
      have hprob_le : (((validPart A).filter (fun ω => ∀ v : S, ω v ≠ some c)).card : ℝ) /
          ((validPart A).card : ℝ) ≤ 1 / (Δ : ℝ) ^ 4 := by
        rw [molloy_prob_c A c]
        have hprod_exp : (∏ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
            ((A v).card : ℝ) / ((A v).card + 1 : ℝ)) ≤
            Real.exp (- ∑ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
              (1 : ℝ) / ((A v).card + 1 : ℝ)) := by
          rw [Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib]
          calc ∏ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
                ((A v).card : ℝ) / ((A v).card + 1 : ℝ)
              = ∏ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
                  (1 - (1 : ℝ) / ((A v).card + 1 : ℝ)) := by
                refine Finset.prod_congr rfl fun v _ => ?_
                have hpos : (0 : ℝ) < ((A v).card : ℝ) + 1 := Nat.cast_add_one_pos _
                field_simp
                ring
            _ ≤ ∏ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
                  (Real.exp ((1 : ℝ) / ((A v).card + 1 : ℝ)))⁻¹ := by
                refine Finset.prod_le_prod (fun v _ => ?_) fun v _ => ?_
                · have hpos : (0 : ℝ) < ((A v).card : ℝ) + 1 := Nat.cast_add_one_pos _
                  rw [sub_nonneg, div_le_one hpos]
                  linarith [Nat.cast_nonneg (α := ℝ) (A v).card]
                · rw [← Real.exp_neg]
                  linarith [Real.add_one_le_exp (-((1 : ℝ) / ((A v).card + 1 : ℝ)))]
        have hsum_eq : ∑ v ∈ Finset.univ.filter (fun v : S => c ∈ A v),
            (1 : ℝ) / ((A v).card + 1 : ℝ) = μc := by
          dsimp only [μc, A₁]
          rw [← Finset.sum_coe_sort (Finset.univ.filter (fun v : S => c ∈ A v))
            (fun v => (1 : ℝ) / ((A v).card + 1 : ℝ))]
          refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun v => by simp) _ _ fun v => rfl
        rw [hsum_eq] at hprod_exp
        have hexp4 : Real.exp (-μc) ≤ 1 / (Δ : ℝ) ^ 4 := by
          have harg : -μc ≤ Real.log (1 / (Δ : ℝ) ^ 4) := by
            rw [one_div, Real.log_inv, Real.log_pow]
            push_cast
            linarith
          calc Real.exp (-μc) ≤ Real.exp (Real.log (1 / (Δ : ℝ) ^ 4)) := Real.exp_le_exp.mpr harg
            _ = 1 / (Δ : ℝ) ^ 4 := Real.exp_log (by positivity)
        exact hprod_exp.trans hexp4
      exact hle1.trans ((div_le_iff₀ hVpos).mp hprob_le)
    · push Not at hμ
      have hsub : (validPart A).filter (fun ω => (∀ v : S, ω v ≠ some c) ∧
          ℓ / 32 < (Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card) ⊆
          (validPart A).filter (fun ω =>
            ((ℓ : ℝ) / 32) ≤ ((Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card : ℝ)) := by
        intro ω hω
        simp only [Finset.mem_filter] at hω ⊢
        refine ⟨hω.1, ?_⟩
        have hlt := hω.2.2
        have hnat : ℓ ≤ 32 * (Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card := by omega
        have hR : (ℓ : ℝ) ≤ 32 * ((Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hle1 : (((validPart A).filter (fun ω => (∀ v : S, ω v ≠ some c) ∧
          ℓ / 32 < (Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card)).card : ℝ) ≤
          (((validPart A).filter (fun ω =>
            ((ℓ : ℝ) / 32) ≤ ((Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card : ℝ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hsplit := validPart_split_card A (fun v : S => c ∈ A v)
        (fun ω => ((ℓ : ℝ) / 32) ≤ ((Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card : ℝ))
        (fun ω₁ => ((ℓ : ℝ) / 32) ≤ ((Finset.univ.filter (fun v : S₁ => ω₁ v = none)).card : ℝ))
        (fun ω => by
          have hc_eq : (Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card =
              (Finset.univ.filter (fun v : S₁ => ω v.1 = none)).card := by
            refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2.1⟩) ?_ ?_ ?_
            · intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              exact hv.2
            · intro v₁ _ v₂ _ heq; exact congrArg Subtype.val heq
            · intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              exact ⟨v.1, by simp [v.2, hv], Subtype.eta v v.2⟩
          rw [hc_eq])
      have hsplit_all := validPart_split_card A (fun v : S => c ∈ A v)
        (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
      simp only [Finset.filter_true] at hsplit_all
      have hch := chernoff_upper_indep A₁ ((ℓ : ℝ) / 32) (4 * Real.log (Δ : ℝ)) hμ
      have hch_mul : (((validPart A).filter (fun ω =>
          ((ℓ : ℝ) / 32) ≤ ((Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card : ℝ))).card : ℝ) ≤
          Real.exp (4 * Real.log (Δ : ℝ) - Real.log 2 * ((ℓ : ℝ) / 32)) * ((validPart A).card : ℝ) := by
        rw [hsplit, hsplit_all]
        push_cast
        calc (((validPart A₁).filter (fun ω₁ => ((ℓ : ℝ) / 32) ≤
                ((Finset.univ.filter (fun v : S₁ => ω₁ v = none)).card : ℝ))).card : ℝ) *
              ((validPart (fun s : {s : S // ¬ c ∈ A s} => A s.1)).card : ℝ)
            ≤ (Real.exp (4 * Real.log (Δ : ℝ) - Real.log 2 * ((ℓ : ℝ) / 32)) *
                ((validPart A₁).card : ℝ)) *
                ((validPart (fun s : {s : S // ¬ c ∈ A s} => A s.1)).card : ℝ) :=
              mul_le_mul_of_nonneg_right hch (Nat.cast_nonneg _)
          _ = Real.exp (4 * Real.log (Δ : ℝ) - Real.log 2 * ((ℓ : ℝ) / 32)) *
                (((validPart A₁).card : ℝ) *
                  ((validPart (fun s : {s : S // ¬ c ∈ A s} => A s.1)).card : ℝ)) := by ring
      exact hle1.trans (hch_mul.trans (mul_le_mul_of_nonneg_right hexp_b (Nat.cast_nonneg _)))
  calc (badB.card : ℝ)
      ≤ ∑ c : Fin k, (((validPart A).filter (fun ω => (∀ v : S, ω v ≠ some c) ∧
          ℓ / 32 < (Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card)).card : ℝ) :=
        hcard_union
    _ ≤ ∑ _c : Fin k, (1 / (Δ : ℝ) ^ 4) * ((validPart A).card : ℝ) :=
        Finset.sum_le_sum fun c _ => hper_c c
    _ = (k : ℝ) * (1 / (Δ : ℝ) ^ 4) * ((validPart A).card : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (1 / (32 * (Δ : ℝ) ^ 3)) * ((validPart A).card : ℝ) := by
        have hk_le : (k : ℝ) * (1 / (Δ : ℝ) ^ 4) ≤ 1 / (32 * (Δ : ℝ) ^ 3) := by
          rw [mul_one_div, div_le_div_iff₀ (pow_pos hΔpos 4) (by positivity)]
          calc (k : ℝ) * (32 * (Δ : ℝ) ^ 3) = (32 * (k : ℝ)) * (Δ : ℝ) ^ 3 := by ring
            _ ≤ (Δ : ℝ) * (Δ : ℝ) ^ 3 := by gcongr
            _ = 1 * (Δ : ℝ) ^ 4 := by ring
        exact mul_le_mul_of_nonneg_right hk_le (Nat.cast_nonneg _)

private lemma molloy_fiber_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (Δ k ℓ : ℕ)
    (hdeg : ∀ v : V, (nbhd1 G v).card ≤ Δ)
    (_hΔ16 : 16 ≤ Δ) (_hℓ4 : 4 ≤ ℓ) (hk1 : 1 ≤ k)
    (hk32 : 32 * (k : ℝ) ≤ (Δ : ℝ))
    (hexp_k : 2 * (ℓ : ℝ) ≤ (k : ℝ) * Real.exp (-(Δ : ℝ) / (k : ℝ)))
    (hexp_a : Real.exp ((ℓ : ℝ) * Real.log 2 - (ℓ : ℝ)) ≤ 1 / (32 * (Δ : ℝ) ^ 3))
    (hexp_b : Real.exp (4 * Real.log (Δ : ℝ) - Real.log 2 * ((ℓ : ℝ) / 32)) ≤ 1 / (Δ : ℝ) ^ 4)
    (u : V) (J : {w : V // ¬ G.Adj u w} → Option (Fin k))
    (hf₀ : ∃ f₀ : PartialColoring G k, (fun w => f₀.1 w.1) = J) :
    let fiber : Finset (PartialColoring G k) :=
      Finset.univ.filter (fun f => (fun w => f.1 w.1) = J)
    ((badEvent G k ℓ u ∩ fiber).card : ℝ) ≤
      (1 / (16 * (Δ : ℝ) ^ 3)) * (fiber.card : ℝ) := by
  intro fiber
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  by_cases hJu : J ⟨u, G.loopless.irrefl u⟩ = none
  · obtain ⟨f₀, hf₀_eq⟩ := hf₀
    have hJprop : ∀ (w₁ w₂ : {w : V // ¬ G.Adj u w}) (c : Fin k),
        G.Adj w₁.1 w₂.1 → J w₁ = some c → J w₂ ≠ some c := by
      intro w₁ w₂ c hadj h1
      rw [← hf₀_eq] at h1 ⊢
      exact f₀.2 w₁.1 w₂.1 c hadj h1
    let S := {v : V // G.Adj u v}
    let A : S → Finset (Fin k) := fun v =>
      Finset.univ.filter (fun c => ∀ w : {w : V // ¬ G.Adj u w}, G.Adj v.1 w.1 → J w ≠ some c)
    have hno_edge_S : ∀ v₁ v₂ : S, ¬ G.Adj v₁.1 v₂.1 := by
      intro v₁ v₂ hadj
      apply htf {u, v₁.1, v₂.1}
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact v₁.2
        · exact v₂.2
        · exact v₁.2.symm
        · exact (hxy rfl).elim
        · exact hadj
        · exact v₂.2.symm
        · exact hadj.symm
        · exact (hxy rfl).elim
      · have huv1 : u ≠ v₁.1 := v₁.2.ne
        have huv2 : u ≠ v₂.1 := v₂.2.ne
        have hv12 : v₁.1 ≠ v₂.1 := hadj.ne
        rw [Finset.card_insert_of_notMem (by simp [huv1, huv2]),
          Finset.card_insert_of_notMem (by simp [hv12]), Finset.card_singleton]
    let toS : PartialColoring G k → (S → Option (Fin k)) := fun f v => f.1 v.1
    have hbij_mem : ∀ f ∈ fiber, toS f ∈ validPart A := by
      intro f hf
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [validPart, Finset.mem_filter, Finset.mem_univ, true_and, A, toS]
      intro v c hvc w hvw
      have hfw : f.1 w.1 = J w := congrFun hf w
      rw [← hfw]
      exact f.2 v.1 w.1 c hvw hvc
    let fromS : ∀ ω ∈ validPart A, PartialColoring G k := fun ω hω =>
      ⟨fun x => if h : G.Adj u x then ω ⟨x, h⟩ else J ⟨x, h⟩, by
        intro x y c hadj hx
        simp only [validPart, Finset.mem_filter, Finset.mem_univ, true_and, A] at hω
        by_cases hux : G.Adj u x <;> by_cases huy : G.Adj u y
        · exact (hno_edge_S ⟨x, hux⟩ ⟨y, huy⟩ hadj).elim
        · simp only [hux, ↓reduceDIte] at hx
          simp only [huy, ↓reduceDIte]
          exact hω ⟨x, hux⟩ c hx ⟨y, huy⟩ hadj
        · simp only [hux, ↓reduceDIte] at hx
          simp only [huy, ↓reduceDIte]
          intro hy
          exact hω ⟨y, huy⟩ c hy ⟨x, hux⟩ hadj.symm hx
        · simp only [hux, ↓reduceDIte] at hx
          simp only [huy, ↓reduceDIte]
          exact hJprop ⟨x, hux⟩ ⟨y, huy⟩ c hadj hx⟩
    have hcard_fiber : fiber.card = (validPart A).card := by
      refine Finset.card_bij (fun f _ => toS f) hbij_mem ?_ ?_
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
        apply Subtype.ext
        funext x
        by_cases hux : G.Adj u x
        · exact congrFun heq ⟨x, hux⟩
        · have h1 := congrFun hf₁ ⟨x, hux⟩
          have h2 := congrFun hf₂ ⟨x, hux⟩
          exact h1.trans h2.symm
      · intro ω hω
        refine ⟨fromS ω hω, ?_, ?_⟩
        · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, fromS]
          funext ⟨w, hw⟩
          simp [hw]
        · funext ⟨v, hv⟩
          simp [toS, fromS, hv]
    have hrem_u : ∀ f ∈ fiber, remList f u = availColors (toS f) := by
      intro f _
      ext c
      simp only [remList, availColors, Finset.mem_filter, Finset.mem_univ, true_and, toS]
      exact ⟨fun h v => h v.1 v.2, fun h w hw => h ⟨w, hw⟩⟩
    have hdeg_u : ∀ f ∈ fiber, ∀ c : Fin k,
        partialColorDeg f u c =
          (Finset.univ.filter (fun v : S => c ∈ A v ∧ toS f v = none)).card := by
      intro f hf c
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [partialColorDeg]
      refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2.1⟩) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        refine ⟨?_, hw.2.1⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        intro z hzw
        have hfz : f.1 z.1 = J z := congrFun hf z
        rw [← hfz]
        exact (Finset.mem_filter.mp hw.2.2).2 z.1 hzw
      · intro w₁ _ w₂ _ heq
        exact congrArg Subtype.val heq
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hv
        refine ⟨v.1, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, remList]
        refine ⟨v.2, hv.2, fun z hvz => ?_⟩
        have huz : ¬ G.Adj u z := fun huz => hno_edge_S v ⟨z, huz⟩ hvz
        have hfz : f.1 z = J ⟨z, huz⟩ := congrFun hf ⟨z, huz⟩
        rw [hfz]
        exact hv.1 ⟨z, huz⟩ hvz
    let badA : Finset (S → Option (Fin k)) :=
      (validPart A).filter (fun ω => (availColors ω).card < ℓ)
    let badB : Finset (S → Option (Fin k)) :=
      (validPart A).filter (fun ω => ∃ c : Fin k, c ∈ availColors ω ∧
        ℓ / 32 < (Finset.univ.filter (fun v : S => c ∈ A v ∧ ω v = none)).card)
    have hbad_le : (badEvent G k ℓ u ∩ fiber).card ≤ badA.card + badB.card := by
      have hsub_toS : (badEvent G k ℓ u ∩ fiber).card ≤ (badA ∪ badB).card := by
        refine Finset.card_le_card_of_injOn toS ?_ ?_
        · intro f hf
          simp only [Finset.mem_coe, Finset.mem_inter] at hf
          have hf_fib := hf.2
          have hf_bad := hf.1
          simp only [badEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hf_bad
          rw [hrem_u f hf_fib] at hf_bad
          simp only [Finset.mem_coe, Finset.mem_union, badA, badB, Finset.mem_filter]
          have hmemA := hbij_mem f hf_fib
          rcases hf_bad.2 with ha | ⟨c, hc, hdeg_c⟩
          · left; exact ⟨hmemA, ha⟩
          · right; refine ⟨hmemA, c, hc, ?_⟩
            rwa [← hdeg_u f hf_fib c]
        · intro f₁ hf₁ f₂ hf₂ heq
          simp only [Finset.mem_coe, Finset.mem_inter, fiber, Finset.mem_filter,
            Finset.mem_univ, true_and] at hf₁ hf₂
          apply Subtype.ext
          funext x
          by_cases hux : G.Adj u x
          · exact congrFun heq ⟨x, hux⟩
          · exact (congrFun hf₁.2 ⟨x, hux⟩).trans (congrFun hf₂.2 ⟨x, hux⟩).symm
      exact hsub_toS.trans (Finset.card_union_le badA badB)
    have hS_le : Fintype.card S ≤ Δ := by
      have hsub : Fintype.card S = (nbhd1 G u).card := by
        rw [Fintype.card_subtype]
        congr
      rw [hsub]
      exact hdeg u
    have hbadA := molloy_badA_bound A hS_le hk1 hexp_k hexp_a
    have hbadB := molloy_badB_bound A hΔpos hk32 hexp_b
    calc ((badEvent G k ℓ u ∩ fiber).card : ℝ)
        ≤ (badA.card : ℝ) + (badB.card : ℝ) := by exact_mod_cast hbad_le
      _ ≤ (1 / (32 * (Δ : ℝ) ^ 3)) * ((validPart A).card : ℝ) +
            (1 / (32 * (Δ : ℝ) ^ 3)) * ((validPart A).card : ℝ) := add_le_add hbadA hbadB
      _ = (1 / (16 * (Δ : ℝ) ^ 3)) * ((validPart A).card : ℝ) := by ring
      _ = (1 / (16 * (Δ : ℝ) ^ 3)) * (fiber.card : ℝ) := by rw [hcard_fiber]
  · have hdisj : badEvent G k ℓ u ∩ fiber = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      rw [Finset.mem_inter] at hf
      have hf1 : f.1 u = none := (Finset.mem_filter.mp hf.1).2.1
      have hf2 : f.1 u = J ⟨u, G.loopless.irrefl u⟩ :=
        congrFun (Finset.mem_filter.mp hf.2).2 ⟨u, G.loopless.irrefl u⟩
      exact hJu (hf2.symm.trans hf1)
    rw [hdisj, Finset.card_empty, Nat.cast_zero]
    positivity

theorem molloy_triangle_free (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree 3 → (∀ v : V, (Finset.univ.filter (G.Adj v)).card ≤ Δ) →
      G.Colorable (Nat.ceil ((1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ))) := by
  obtain ⟨Δ₀, hΔ₀⟩ := molloy_params_exists δ hδ0 hδ1
  refine ⟨Δ₀, fun Δ hΔ {V} _ _ G _ htf hdeg => ?_⟩
  obtain ⟨hΔ16, hℓ4, hk1, hk32, hexp_k, hexp_a, hexp_b⟩ := hΔ₀ Δ hΔ
  set k := Nat.ceil ((1 + δ) * (Δ : ℝ) / Real.log (Δ : ℝ))
  set ℓ := Nat.floor ((Δ : ℝ) ^ (δ / 3))
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hp0 : 0 ≤ 1 / (16 * (Δ : ℝ) ^ 3) := by positivity
  have hpd : 4 * (1 / (16 * (Δ : ℝ) ^ 3)) * (((3 * Δ ^ 3 : ℕ) : ℝ) + 1) ≤ 1 := by
    have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ)
    push_cast
    rw [mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith [pow_pos hΔpos 2]
  have hΓ_card : ∀ u : V, (molloyGamma G u).card ≤ 3 * Δ ^ 3 :=
    molloyGamma_card G Δ (by omega) hdeg
  have hlop : ∀ u : V, ∀ T : Finset V, u ∉ T → (∀ v ∈ T, v ∉ molloyGamma G u) →
      ((badEvent G k ℓ u ∩ good (badEvent G k ℓ) T).card : ℝ) ≤
        (1 / (16 * (Δ : ℝ) ^ 3)) * ((good (badEvent G k ℓ) T).card : ℝ) := by
    intro u T huT hTΓ
    let Out := {w : V // ¬ G.Adj u w}
    let proj : PartialColoring G k → (Out → Option (Fin k)) := fun f w => f.1 w.1
    let fibers := (good (badEvent G k ℓ) T).image proj
    have hgood_fib : ((good (badEvent G k ℓ) T).card : ℝ) =
        ∑ J ∈ fibers, ((Finset.univ.filter (fun f : PartialColoring G k => proj f = J)).card : ℝ) := by
      have h1 : (good (badEvent G k ℓ) T).card =
          ∑ J ∈ fibers, ((good (badEvent G k ℓ) T).filter (fun f => proj f = J)).card := by
        exact Finset.card_eq_sum_card_fiberwise (fun f hf => Finset.mem_image_of_mem proj hf)
      rw [h1]
      push_cast
      refine Finset.sum_congr rfl fun J hJ => congrArg Nat.cast (congrArg Finset.card ?_)
      obtain ⟨f₀, hf₀_good, hf₀_proj⟩ := Finset.mem_image.mp hJ
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hf; exact hf.2
      · intro hf_proj
        refine ⟨?_, hf_proj⟩
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hf₀_good ⊢
        intro v hvT
        have hvu : v ≠ u := fun h => huT (h ▸ hvT)
        have hcongr := mem_badEvent_congr G k ℓ u v hvu (hTΓ v hvT) f f₀
          (fun w hw => congrFun (hf_proj.trans hf₀_proj.symm) ⟨w, hw⟩)
        rw [hcongr]
        exact hf₀_good v hvT
    have hbad_fib : ((badEvent G k ℓ u ∩ good (badEvent G k ℓ) T).card : ℝ) =
        ∑ J ∈ fibers, ((badEvent G k ℓ u ∩
          Finset.univ.filter (fun f : PartialColoring G k => proj f = J)).card : ℝ) := by
      have h1 : (badEvent G k ℓ u ∩ good (badEvent G k ℓ) T).card =
          ∑ J ∈ fibers, ((badEvent G k ℓ u ∩ good (badEvent G k ℓ) T).filter
            (fun f => proj f = J)).card := by
        refine Finset.card_eq_sum_card_fiberwise (fun f hf => ?_)
        exact Finset.mem_image_of_mem proj (Finset.mem_inter.mp hf).2
      rw [h1]
      push_cast
      refine Finset.sum_congr rfl fun J hJ => congrArg Nat.cast (congrArg Finset.card ?_)
      obtain ⟨f₀, hf₀_good, hf₀_proj⟩ := Finset.mem_image.mp hJ
      ext f
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hfbad, _⟩, hfproj⟩; exact ⟨hfbad, hfproj⟩
      · rintro ⟨hfbad, hfproj⟩
        refine ⟨⟨hfbad, ?_⟩, hfproj⟩
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hf₀_good ⊢
        intro v hvT
        have hvu : v ≠ u := fun h => huT (h ▸ hvT)
        have hcongr := mem_badEvent_congr G k ℓ u v hvu (hTΓ v hvT) f f₀
          (fun w hw => congrFun (hfproj.trans hf₀_proj.symm) ⟨w, hw⟩)
        rw [hcongr]
        exact hf₀_good v hvT
    rw [hbad_fib, hgood_fib, Finset.mul_sum]
    refine Finset.sum_le_sum fun J hJ => ?_
    obtain ⟨f₀, _, hf₀_proj⟩ := Finset.mem_image.mp hJ
    exact molloy_fiber_bound G htf Δ k ℓ hdeg hΔ16 hℓ4 hk1 hk32 hexp_k hexp_a hexp_b u J ⟨f₀, hf₀_proj⟩
  obtain ⟨f, hf⟩ := lll_symmetric (badEvent G k ℓ) (molloyGamma G)
    (1 / (16 * (Δ : ℝ) ^ 3)) (3 * Δ ^ 3) hp0 hpd hΓ_card hlop
  let U := {u : V // f.1 u = none}
  let GU : SimpleGraph U := G.induce {u : V | f.1 u = none}
  let LU : U → Finset (Fin k) := fun u => remList f u.1
  have hLU_card : ∀ u : U, ℓ ≤ (LU u).card := by
    intro u
    by_contra hlt
    have h1 := hf u.1
    simp only [badEvent, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at h1
    exact h1 u.2 (Or.inl (Nat.lt_of_not_le hlt))
  have hLU_deg : ∀ u : U, ∀ c ∈ LU u,
      (Finset.univ.filter (fun w : U => GU.Adj u w ∧ c ∈ LU w)).card ≤ ℓ / 32 := by
    intro u c hc
    by_contra hlt
    have h1 := hf u.1
    simp only [badEvent, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at h1
    apply h1 u.2
    right
    refine ⟨c, hc, ?_⟩
    have hle : (Finset.univ.filter (fun w : U => GU.Adj u w ∧ c ∈ LU w)).card ≤
        partialColorDeg f u.1 c := by
      refine Finset.card_le_card_of_injOn (fun w : U => w.1) ?_ ?_
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact ⟨hw.1, w.2, hw.2⟩
      · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
    exact lt_of_lt_of_le (Nat.lt_of_not_le hlt) hle
  obtain ⟨g, hg_mem, hg_adj⟩ := list_colorable_of_small_deg GU LU ℓ (ℓ / 32)
    hℓ4 hLU_card (Nat.mul_div_le ℓ 32) hLU_deg
  let col : V → Fin k := fun v =>
    if h : f.1 v = none then g ⟨v, h⟩
    else (f.1 v).get (Option.isSome_iff_ne_none.mpr h)
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v huv heq
  dsimp only [col] at heq
  by_cases hu : f.1 u = none <;> by_cases hv : f.1 v = none
  · simp only [hu, hv, ↓reduceDIte] at heq
    exact hg_adj ⟨u, hu⟩ ⟨v, hv⟩ huv heq
  · obtain ⟨cv, hcv⟩ := Option.ne_none_iff_exists'.mp hv
    simp only [hu, hv, ↓reduceDIte] at heq
    have hmem : g ⟨u, hu⟩ ∈ LU ⟨u, hu⟩ := hg_mem ⟨u, hu⟩
    simp only [LU, remList, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hget : (f.1 v).get (Option.isSome_iff_ne_none.mpr hv) = cv := by simp [hcv]
    rw [hget] at heq
    exact hmem v huv (by rw [hcv, heq])
  · obtain ⟨cu, hcu⟩ := Option.ne_none_iff_exists'.mp hu
    simp only [hu, hv, ↓reduceDIte] at heq
    have hmem : g ⟨v, hv⟩ ∈ LU ⟨v, hv⟩ := hg_mem ⟨v, hv⟩
    simp only [LU, remList, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hget : (f.1 u).get (Option.isSome_iff_ne_none.mpr hu) = cu := by simp [hcu]
    rw [hget] at heq
    exact hmem u huv.symm (by rw [hcu, heq])
  · obtain ⟨cu, hcu⟩ := Option.ne_none_iff_exists'.mp hu
    obtain ⟨cv, hcv⟩ := Option.ne_none_iff_exists'.mp hv
    simp only [hu, hv, ↓reduceDIte] at heq
    have hgetu : (f.1 u).get (Option.isSome_iff_ne_none.mpr hu) = cu := by simp [hcu]
    have hgetv : (f.1 v).get (Option.isSome_iff_ne_none.mpr hv) = cv := by simp [hcv]
    rw [hgetu, hgetv] at heq
    exact f.2 u v cu huv hcu (by rw [hcv, heq])

end Molloy

section DaviesIllingworth

private def diFun (x : ℝ) : ℝ := Real.sqrt (x / Real.log x)

private lemma log_ge_two_of_ge_16 {x : ℝ} (hx : 16 ≤ x) : 2 ≤ Real.log x := by
  have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 < 16 := by
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have hpow : (Real.exp 1) ^ 2 ≤ (2.72 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he 2
    linarith [show (2.72 : ℝ) ^ 2 < 16 by norm_num]
  have hex : Real.exp 2 ≤ x := le_trans he2.le hx
  calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) hex

private lemma diFun_hasDerivAt {x : ℝ} (hx : 16 ≤ x) :
    HasDerivAt diFun (((Real.log x - 1) / (Real.log x) ^ 2) / (2 * Real.sqrt (x / Real.log x))) x := by
  have hx0 : x ≠ 0 := by linarith
  have hlog2 : 2 ≤ Real.log x := log_ge_two_of_ge_16 hx
  have hlog0 : Real.log x ≠ 0 := by linarith
  have hdiv_pos : 0 < x / Real.log x := div_pos (by linarith) (by linarith)
  have hinner : HasDerivAt (fun t : ℝ => t / Real.log t)
      ((1 * Real.log x - x * x⁻¹) / (Real.log x) ^ 2) x :=
    (hasDerivAt_id x).div (Real.hasDerivAt_log hx0) hlog0
  have hinner' : HasDerivAt (fun t : ℝ => t / Real.log t)
      ((Real.log x - 1) / (Real.log x) ^ 2) x := by
    convert hinner using 2
    rw [one_mul, mul_inv_cancel₀ hx0]
  unfold diFun
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    hinner'.sqrt hdiv_pos.ne'

private lemma diFun_monotoneOn : MonotoneOn diFun (Set.Ici 16) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 16)
    (f' := fun x => ((Real.log x - 1) / (Real.log x) ^ 2) / (2 * Real.sqrt (x / Real.log x)))
    ?_ ?_ ?_
  · intro x hx
    exact (diFun_hasDerivAt hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (diFun_hasDerivAt (le_of_lt hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx16 : 16 ≤ x := le_of_lt hx
    have hlog2 : 2 ≤ Real.log x := log_ge_two_of_ge_16 hx16
    have hnum : 0 ≤ Real.log x - 1 := by linarith
    positivity

private lemma diFun_mvt_diff {n : ℕ} {a : ℝ} (ha16 : 16 ≤ a) (han : a < (n : ℝ)) :
    ((n : ℝ) - a) * ((1 - 1 / Real.log a) / (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) ≤
      diFun (n : ℝ) - diFun a := by
  have hcont : ContinuousOn diFun (Set.Icc a (n : ℝ)) := fun x hx =>
    (diFun_hasDerivAt (ha16.trans hx.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a (n : ℝ),
      HasDerivAt diFun (((Real.log x - 1) / (Real.log x) ^ 2) / (2 * Real.sqrt (x / Real.log x))) x :=
    fun x hx => diFun_hasDerivAt (ha16.trans hx.1.le)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope diFun _ han hcont hderiv
  have hc16 : 16 ≤ c := ha16.trans hc.1.le
  have hlog_a : 2 ≤ Real.log a := log_ge_two_of_ge_16 ha16
  have hlog_c : 2 ≤ Real.log c := log_ge_two_of_ge_16 hc16
  have hlog_ac : Real.log a ≤ Real.log c := Real.log_le_log (by linarith) hc.1.le
  have hlog_cn : Real.log c ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) hc.2.le
  have hden_eq : Real.log c * Real.sqrt (c / Real.log c) = Real.sqrt (c * Real.log c) := by
    have hlogpos : 0 < Real.log c := by linarith
    conv_lhs => arg 1; rw [← Real.sqrt_sq hlogpos.le]
    rw [← Real.sqrt_mul (sq_nonneg (Real.log c))]
    refine congrArg Real.sqrt ?_
    rw [sq, mul_assoc, mul_div_cancel₀ c hlogpos.ne', mul_comm]
  have hderiv_eq : ((Real.log c - 1) / (Real.log c) ^ 2) / (2 * Real.sqrt (c / Real.log c)) =
      (1 - 1 / Real.log c) / (2 * Real.sqrt (c * Real.log c)) := by
    have hlog0 : Real.log c ≠ 0 := by linarith
    calc ((Real.log c - 1) / (Real.log c) ^ 2) / (2 * Real.sqrt (c / Real.log c))
        = ((Real.log c - 1) / Real.log c) / (2 * (Real.log c * Real.sqrt (c / Real.log c))) := by
          field_simp [hlog0]
      _ = (1 - 1 / Real.log c) / (2 * Real.sqrt (c * Real.log c)) := by
          rw [hden_eq]
          congr 1
          field_simp [hlog0]
  have hderiv_ge : (1 - 1 / Real.log a) / (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤
      (1 - 1 / Real.log c) / (2 * Real.sqrt (c * Real.log c)) := by
    have hnum : 1 - 1 / Real.log a ≤ 1 - 1 / Real.log c := by
      have : 1 / Real.log c ≤ 1 / Real.log a := one_div_le_one_div_of_le (by linarith) hlog_ac
      linarith
    have hnum_nn : 0 ≤ 1 - 1 / Real.log c := by
      have : 1 / Real.log c ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hden_le : Real.sqrt (c * Real.log c) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul hc.2.le hlog_cn (by linarith) (by linarith)
    have hden_pos : 0 < 2 * Real.sqrt (c * Real.log c) := by
      have : 0 < c * Real.log c := mul_pos (by linarith) (by linarith)
      exact mul_pos (by norm_num) (Real.sqrt_pos.mpr this)
    exact div_le_div₀ hnum_nn hnum hden_pos (by linarith)
  have hsub_pos : 0 < (n : ℝ) - a := sub_pos.mpr han
  have hslope' : (1 - 1 / Real.log a) / (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤
      (diFun (n : ℝ) - diFun a) / ((n : ℝ) - a) := by
    rw [← hslope, hderiv_eq]
    exact hderiv_ge
  exact (le_div_iff₀' hsub_pos).mp hslope'

private lemma di_params_exists (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (Δ₀ : ℕ) :
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ n ≥ N₀,
      let d := Nat.floor (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      16 ≤ n ∧ Δ₀ ≤ d ∧ 16 ≤ d ∧
        (n : ℝ) / 2 ≤ (n : ℝ) - Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ∧
        1 / Real.log ((n : ℝ) / 2) ≤ δ / 2 ∧
        (Nat.ceil ((1 + δ) * (d : ℝ) / Real.log (d : ℝ)) : ℝ) ≤ (2 + 4 * δ) * diFun (n : ℝ) := by
  have hc_logn : ∀ᶠ x : ℝ in atTop, 100 ≤ x := eventually_ge_atTop 100
  have hlog_ge : ∀ᶠ x : ℝ in atTop, 2 / δ ≤ Real.log (x / 2) :=
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).eventually
      (eventually_ge_atTop (2 / δ))
  have hlog_big : ∀ᶠ x : ℝ in atTop,
      (2 * (2 + δ) * Real.log 2) / δ ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have ho_id : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1 / 4 : ℝ) * ‖x ^ (1 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound (by norm_num)
  have ho_half : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (δ ^ 2 / 4 : ℝ) * ‖x ^ (1 / 2 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by positivity)
  have hsqrt_big : ∀ᶠ x : ℝ in atTop, ((Δ₀ : ℝ) + 17) ^ 2 ≤ x :=
    eventually_ge_atTop (((Δ₀ : ℝ) + 17) ^ 2)
  have hevR : ∀ᶠ x : ℝ in atTop,
      100 ≤ x ∧ 2 / δ ≤ Real.log (x / 2) ∧
        (2 * (2 + δ) * Real.log 2) / δ ≤ Real.log x ∧
        Real.log x ≤ (1 / 4) * x ∧
        Real.log x ≤ (δ ^ 2 / 4) * Real.sqrt x ∧
        ((Δ₀ : ℝ) + 17) ^ 2 ≤ x := by
    filter_upwards [hc_logn, hlog_ge, hlog_big, ho_id, ho_half, hsqrt_big] with x h1 h2 h3 h4 h5 h6
    have hxpos : 0 ≤ x := by linarith
    have hlognn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hlognn, Real.rpow_one, Real.norm_of_nonneg hxpos] at h4
    rw [Real.norm_of_nonneg hlognn, ← Real.sqrt_eq_rpow,
      Real.norm_of_nonneg (Real.sqrt_nonneg x)] at h5
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hevN : ∀ᶠ n : ℕ in atTop,
      100 ≤ (n : ℝ) ∧ 2 / δ ≤ Real.log ((n : ℝ) / 2) ∧
        (2 * (2 + δ) * Real.log 2) / δ ≤ Real.log (n : ℝ) ∧
        Real.log (n : ℝ) ≤ (1 / 4) * (n : ℝ) ∧
        Real.log (n : ℝ) ≤ (δ ^ 2 / 4) * Real.sqrt (n : ℝ) ∧
        ((Δ₀ : ℝ) + 17) ^ 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually hevR
  rw [Filter.eventually_atTop] at hevN
  obtain ⟨N₁, hN₁⟩ := hevN
  refine ⟨max 100 N₁, le_max_left 100 N₁, fun n hn => ?_⟩
  have hn100 : 100 ≤ n := le_trans (le_max_left 100 N₁) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_max_right 100 N₁) hn
  obtain ⟨hn100R, hlog2_ge, hlog_n_big, hlog_lin, hlog_sqrt, hsqrt_n_big⟩ := hN₁ n hnN₁
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_n_pos : 1 ≤ Real.log (n : ℝ) := by
    have hle : Real.log ((n : ℝ) / 2) ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) (by linarith)
    have h4 : (4 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    linarith
  dsimp only
  set d := Nat.floor (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    apply Real.sqrt_le_sqrt
    exact le_mul_of_one_le_right hnpos.le hlog_n_pos
  have hsqrt_ge : (Δ₀ : ℝ) + 17 ≤ Real.sqrt (n : ℝ) := by
    have h1 : Real.sqrt (((Δ₀ : ℝ) + 17) ^ 2) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsqrt_n_big
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hd_gt : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) - 1 < (d : ℝ) := Nat.sub_one_lt_floor _
  have hd_le : (d : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hd_ge_half : Real.sqrt (n : ℝ) / 2 ≤ (d : ℝ) := by linarith
  have hΔd : Δ₀ ≤ d := by exact_mod_cast (by linarith : (Δ₀ : ℝ) ≤ (d : ℝ))
  have hd16 : 16 ≤ d := by exact_mod_cast (by linarith : (16 : ℝ) ≤ (d : ℝ))
  have hhalf : (n : ℝ) / 2 ≤ (n : ℝ) - Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have hmul : (n : ℝ) * Real.log (n : ℝ) ≤ ((n : ℝ) / 2) ^ 2 := by nlinarith
    have hsqrt : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) / 2 := by
      calc Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
          ≤ Real.sqrt (((n : ℝ) / 2) ^ 2) := Real.sqrt_le_sqrt hmul
        _ = (n : ℝ) / 2 := Real.sqrt_sq (by linarith)
    linarith
  have hinv_log : 1 / Real.log ((n : ℝ) / 2) ≤ δ / 2 := by
    have h4 : (4 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hlpos : 0 < Real.log ((n : ℝ) / 2) := by linarith
    rw [div_le_div_iff₀ hlpos (by norm_num)]
    have hmul := (div_le_iff₀ hδ0).mp hlog2_ge
    nlinarith
  have hceil_le : (Nat.ceil ((1 + δ) * (d : ℝ) / Real.log (d : ℝ)) : ℝ) ≤
      (2 + 4 * δ) * diFun (n : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith [show (16 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd16]
    have hlogd_ge2 : 2 ≤ Real.log (d : ℝ) := log_ge_two_of_ge_16 (by exact_mod_cast hd16)
    have hlogd_lower : (1 / (2 + δ)) * Real.log (n : ℝ) ≤ Real.log (d : ℝ) := by
      have h1 : Real.log (Real.sqrt (n : ℝ) / 2) ≤ Real.log (d : ℝ) :=
        Real.log_le_log (div_pos (Real.sqrt_pos.mpr hnpos) (by norm_num)) hd_ge_half
      have h2 : Real.log (Real.sqrt (n : ℝ) / 2) = (1 / 2) * Real.log (n : ℝ) - Real.log 2 := by
        rw [Real.log_div (Real.sqrt_pos.mpr hnpos).ne' (by norm_num), Real.sqrt_eq_rpow,
          Real.log_rpow hnpos]
      have h3 : Real.log 2 ≤ (δ / (2 * (2 + δ))) * Real.log (n : ℝ) := by
        have hm := (div_le_iff₀ hδ0).mp hlog_n_big
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (2 + δ))]
        nlinarith
      have h4 : (1 / (2 + δ)) * Real.log (n : ℝ) = (1 / 2) * Real.log (n : ℝ) -
          (δ / (2 * (2 + δ))) * Real.log (n : ℝ) := by
        field_simp
        ring
      linarith
    have hterm_le : (1 + δ) * (d : ℝ) / Real.log (d : ℝ) ≤ (2 + 7 / 2 * δ) * diFun (n : ℝ) := by
      have hmain_div : (1 + δ) * (d : ℝ) / Real.log (d : ℝ) ≤
          (1 + δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) /
            ((1 / (2 + δ)) * Real.log (n : ℝ)) := by
        apply div_le_div₀ (by positivity)
        · exact mul_le_mul_of_nonneg_left hd_le (by linarith)
        · exact mul_pos (by positivity) (by linarith)
        · exact hlogd_lower
      have hsqrt_id : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / Real.log (n : ℝ) = diFun (n : ℝ) := by
        have hl : 0 < Real.log (n : ℝ) := by linarith
        rw [diFun, Real.sqrt_div hnpos.le, Real.sqrt_mul hnpos.le]
        have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
          Real.mul_self_sqrt hl.le
        conv_lhs => arg 2; rw [← hsq]
        field_simp [Real.sqrt_ne_zero'.mpr hl]
      have hsimp : (1 + δ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) /
            ((1 / (2 + δ)) * Real.log (n : ℝ)) =
          ((1 + δ) * (2 + δ)) * diFun (n : ℝ) := by
        rw [← hsqrt_id]
        field_simp [(by linarith : (0 : ℝ) < 2 + δ).ne', (by linarith : (0 : ℝ) < Real.log (n : ℝ)).ne']
      have hcoeff : (1 + δ) * (2 + δ) ≤ 2 + 7 / 2 * δ := by nlinarith
      have hdi_nn : 0 ≤ diFun (n : ℝ) := Real.sqrt_nonneg _
      exact hmain_div.trans (by rw [hsimp]; exact mul_le_mul_of_nonneg_right hcoeff hdi_nn)
    have h1_le_di : 1 ≤ (δ / 2) * diFun (n : ℝ) := by
      have hdi_sq : (2 / δ) ^ 2 ≤ (diFun (n : ℝ)) ^ 2 := by
        have hl : 0 < Real.log (n : ℝ) := by linarith
        rw [diFun, Real.sq_sqrt (div_nonneg hnpos.le hl.le), le_div_iff₀ hl]
        have h1 : (2 / δ) ^ 2 * Real.log (n : ℝ) = (4 / δ ^ 2) * Real.log (n : ℝ) := by ring
        rw [h1]
        have h2 : (4 / δ ^ 2) * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          calc (4 / δ ^ 2) * Real.log (n : ℝ)
              ≤ (4 / δ ^ 2) * ((δ ^ 2 / 4) * Real.sqrt (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hlog_sqrt (by positivity)
            _ = Real.sqrt (n : ℝ) := by field_simp [hδ0.ne']
        have h3 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
          calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith)
            _ = (n : ℝ) := Real.sqrt_sq hnpos.le
        exact h2.trans h3
      have h2δ : 2 / δ ≤ diFun (n : ℝ) := by
        have hsq := Real.sqrt_le_sqrt hdi_sq
        rw [Real.sqrt_sq (by positivity)] at hsq
        change 2 / δ ≤ Real.sqrt (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ^ 2) at hsq
        rwa [Real.sqrt_sq (Real.sqrt_nonneg _)] at hsq
      have hmul := mul_le_mul_of_nonneg_left h2δ (by positivity : 0 ≤ δ / 2)
      rwa [show (δ / 2) * (2 / δ) = 1 by field_simp [hδ0.ne']] at hmul
    have hceil_lt : (Nat.ceil ((1 + δ) * (d : ℝ) / Real.log (d : ℝ)) : ℝ) <
        (1 + δ) * (d : ℝ) / Real.log (d : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨by omega, hΔd, hd16, hhalf, hinv_log, hceil_le⟩

private lemma di_remove_nbhd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (v : Fin n) :
    let m := (Finset.univ.filter (G.Adj v)).card
    ∃ (G' : SimpleGraph (Fin (n - m))), G'.CliqueFree 3 ∧
      ∀ k' : ℕ, G'.Colorable k' → G.Colorable (k' + 1) := by
  intro m
  let R := Finset.univ.filter (fun w : Fin n => ¬ G.Adj v w)
  have hmR : m + R.card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun w => G.Adj v w)
    simpa [m, R] using h
  have hcard_R : R.card = n - m := by omega
  have hcard_sub : Fintype.card {w : Fin n // ¬ G.Adj v w} = n - m := by
    rw [Fintype.card_subtype]
    exact hcard_R
  let e : {w : Fin n // ¬ G.Adj v w} ≃ Fin (n - m) := Fintype.equivFinOfCardEq hcard_sub
  let G' : SimpleGraph (Fin (n - m)) := SimpleGraph.comap (fun i => (e.symm i).1) G
  refine ⟨G', ?_, ?_⟩
  · intro s hs
    apply htf (s.image (fun i => (e.symm i).1))
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      have hij : i ≠ j := fun heq => hxy (by rw [heq])
      exact hs.1 hi hj hij
    · rw [Finset.card_image_of_injective _ (fun i j heq =>
        e.symm.injective (Subtype.ext heq))]
      exact hs.2
  · intro k' ⟨c'⟩
    let col : Fin n → Fin (k' + 1) := fun w =>
      if h : G.Adj v w then Fin.last k'
      else (c' (e ⟨w, h⟩)).castSucc
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro x y hxy heq
    dsimp only [col] at heq
    by_cases hx : G.Adj v x <;> by_cases hy : G.Adj v y
    · apply htf {v, x, y}
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact hx
        · exact hy
        · exact hx.symm
        · exact (hab rfl).elim
        · exact hxy
        · exact hy.symm
        · exact hxy.symm
        · exact (hab rfl).elim
      · have hvx : v ≠ x := hx.ne
        have hvy : v ≠ y := hy.ne
        have hxy_ne : x ≠ y := hxy.ne
        rw [Finset.card_insert_of_notMem (by simp [hvx, hvy]),
          Finset.card_insert_of_notMem (by simp [hxy_ne]), Finset.card_singleton]
    · simp only [hx, hy, ↓reduceDIte] at heq
      exact (Fin.castSucc_lt_last _).ne heq.symm
    · simp only [hx, hy, ↓reduceDIte] at heq
      exact (Fin.castSucc_lt_last _).ne heq
    · simp only [hx, hy, ↓reduceDIte] at heq
      have hceq : c' (e ⟨x, hx⟩) = c' (e ⟨y, hy⟩) := Fin.castSucc_injective k' heq
      have hadj' : G'.Adj (e ⟨x, hx⟩) (e ⟨y, hy⟩) := by
        simpa [G'] using hxy
      exact c'.valid hadj' hceq

private lemma di_induction (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 + 4 * δ) * (if n < 16 then 0 else diFun (n : ℝ)) + (N₀ : ℝ) := by
  obtain ⟨Δ₀, hΔ₀⟩ := molloy_triangle_free δ hδ0 (by linarith)
  obtain ⟨N₀, hN₀100, hN₀_prop⟩ := di_params_exists δ hδ0 hδ1 Δ₀
  refine ⟨N₀, by omega, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G htf
    let := Classical.decRel G.Adj
    by_cases hn : n < N₀
    · refine ⟨n, by simpa using G.colorable_of_fintype, ?_⟩
      have hnonneg : 0 ≤ (2 + 4 * δ) * (if n < 16 then 0 else diFun (n : ℝ)) := by
        split_ifs
        · norm_num
        · exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      have hnle : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hn.le
      linarith
    · have hnN₀ : N₀ ≤ n := Nat.le_of_not_lt hn
      obtain ⟨hn16, hΔd, hd16, hhalf, hinv_log, hceil_le⟩ := hN₀_prop n hnN₀
      have hn_not_lt : ¬ n < 16 := not_lt.mpr hn16
      simp only [hn_not_lt, ↓reduceIte]
      set d := Nat.floor (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      by_cases hdeg : ∀ v : Fin n, (Finset.univ.filter (G.Adj v)).card ≤ d
      · have hcol := hΔ₀ d hΔd G htf hdeg
        refine ⟨Nat.ceil ((1 + δ) * (d : ℝ) / Real.log (d : ℝ)), hcol, ?_⟩
        have hN₀nn : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg _
        linarith
      · push Not at hdeg
        obtain ⟨v, hv⟩ := hdeg
        set m := (Finset.univ.filter (G.Adj v)).card
        have hm_pos : 0 < m := by omega
        have hm_le : m ≤ n := by
          simpa [m] using Finset.card_le_univ (Finset.univ.filter (G.Adj v))
        have hn'_lt : n - m < n := Nat.sub_lt (by omega) hm_pos
        obtain ⟨G', hG'tf, hG'lift⟩ := di_remove_nbhd G htf v
        obtain ⟨k', hG'col, hk'le⟩ := ih (n - m) hn'_lt G' hG'tf
        refine ⟨k' + 1, hG'lift k' hG'col, ?_⟩
        have hdm : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < (m : ℝ) := by
          have hdm_nat : d + 1 ≤ m := hv
          have h1 : (d : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hdm_nat
          have h2 : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
          linarith
        let a := (n : ℝ) - Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
        have han_lt : ((n - m : ℕ) : ℝ) < a := by
          rw [Nat.cast_sub hm_le]
          linarith
        have ha16 : 16 ≤ a := by
          have h16n : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 32 ≤ n)
          linarith
        have han : a < (n : ℝ) := by
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hlog_ge2 : 2 ≤ Real.log (n : ℝ) := log_ge_two_of_ge_16 (by exact_mod_cast hn16)
          have hspos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
            Real.sqrt_pos.mpr (mul_pos hnpos (by linarith))
          linarith
        have hg_le : (if n - m < 16 then 0 else diFun ((n - m : ℕ) : ℝ)) ≤ diFun a := by
          split_ifs with h16
          · exact Real.sqrt_nonneg _
          · have hn'16 : (16 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
              exact_mod_cast (Nat.le_of_not_lt h16)
            exact diFun_monotoneOn hn'16 ha16 han_lt.le
        have hmvt := diFun_mvt_diff ha16 han
        have hdiff_eq : (n : ℝ) - a = Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          dsimp only [a]; ring
        have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by linarith
        have hlog_half : Real.log ((n : ℝ) / 2) ≤ Real.log a :=
          Real.log_le_log (by linarith) hhalf
        have h32n : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 32 ≤ n)
        have hlog2_pos : 0 < Real.log ((n : ℝ) / 2) :=
          lt_of_lt_of_le (by norm_num) (log_ge_two_of_ge_16 (by linarith))
        have hinv_a : 1 / Real.log a ≤ δ / 2 := by
          have h1 : 1 / Real.log a ≤ 1 / Real.log ((n : ℝ) / 2) :=
            one_div_le_one_div_of_le hlog2_pos hlog_half
          exact h1.trans hinv_log
        have hmul_eq : ((n : ℝ) - a) *
            ((1 - 1 / Real.log a) / (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) =
            (1 - 1 / Real.log a) / 2 := by
          rw [hdiff_eq]
          field_simp [hsqrt_pos.ne']
        rw [hmul_eq] at hmvt
        have hdiff_ge : (1 - δ / 2) / 2 ≤ diFun (n : ℝ) - diFun a := by linarith
        have hstep_gap : 1 ≤ (2 + 4 * δ) * (diFun (n : ℝ) - diFun a) := by
          have hmul1 : (2 + 4 * δ) * ((1 - δ / 2) / 2) ≤
              (2 + 4 * δ) * (diFun (n : ℝ) - diFun a) :=
            mul_le_mul_of_nonneg_left hdiff_ge (by linarith)
          have hquad : 1 ≤ (2 + 4 * δ) * ((1 - δ / 2) / 2) := by
            have hsimp : (2 + 4 * δ) * ((1 - δ / 2) / 2) = 1 + δ * (3 / 2 - δ) := by ring
            rw [hsimp]
            nlinarith
          exact hquad.trans hmul1
        have hcast : ((k' + 1 : ℕ) : ℝ) = (k' : ℝ) + 1 := by push_cast; ring
        have hk'_a : (k' : ℝ) ≤ (2 + 4 * δ) * diFun a + (N₀ : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hg_le (by linarith : 0 ≤ 2 + 4 * δ)
          linarith
        linarith

end DaviesIllingworth

end

end Erdos1104Upper

theorem OMA.msl_closed_H1 : OMA.R_Erdos1013_erdos_1013_variants_lower_R1.H1 := by
  intro ε hε
  let δ := min (ε / 5) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have h4δ : 4 * δ ≤ (4 / 5) * ε := by
    have : δ ≤ ε / 5 := min_le_left _ _
    linarith
  obtain ⟨N₀, hN₀16, hcol_bound⟩ := Erdos1104Upper.di_induction δ hδ0 hδ1
  have ho_half : ∀ᶠ x : ℝ in Filter.atTop,
      ‖Real.log x‖ ≤ ((ε / (5 * max (N₀ : ℝ) 1)) ^ 2 / 2 : ℝ) * ‖x ^ (1 / 2 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by positivity)
  have hevR : ∀ᶠ x : ℝ in Filter.atTop,
      16 ≤ x ∧
        Real.log x ≤ (ε / (5 * max (N₀ : ℝ) 1)) ^ 2 * Real.sqrt x := by
    filter_upwards [Filter.eventually_ge_atTop 16, ho_half] with x hx16 hlog
    have hlognn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hlognn, ← Real.sqrt_eq_rpow,
      Real.norm_of_nonneg (Real.sqrt_nonneg x)] at hlog
    have hnn : 0 ≤ (ε / (5 * max (N₀ : ℝ) 1)) ^ 2 * Real.sqrt x := by positivity
    exact ⟨hx16, by linarith⟩
  have hevN : ∀ᶠ n : ℕ in Filter.atTop,
      16 ≤ (n : ℝ) ∧
        Real.log (n : ℝ) ≤ (ε / (5 * max (N₀ : ℝ) 1)) ^ 2 * Real.sqrt (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually hevR
  filter_upwards [hevN] with n ⟨hn16R, hlogn_le⟩
  have hn16 : 16 ≤ n := by exact_mod_cast hn16R
  have hn_not_lt : ¬ n < 16 := not_lt.mpr hn16
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_ge2 : 2 ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp 2 < 16 := by
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      have hpow : (Real.exp 1) ^ 2 ≤ (2.72 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he 2
      linarith [show (2.72 : ℝ) ^ 2 < 16 by norm_num]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 2) (le_trans he2.le hn16R)
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hdi_eq : Erdos1104Upper.diFun (n : ℝ) = Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) :=
    Real.sqrt_div hnpos.le _
  have hN₀_le : (N₀ : ℝ) ≤ (ε / 5) * Erdos1104Upper.diFun (n : ℝ) := by
    let c := ε / (5 * max (N₀ : ℝ) 1)
    have hc_pos : 0 < c := by positivity
    have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq hnpos.le
    have hsq : (1 / c) ^ 2 ≤ (Erdos1104Upper.diFun (n : ℝ)) ^ 2 := by
      rw [Erdos1104Upper.diFun, Real.sq_sqrt (div_nonneg hnpos.le hlogpos.le), le_div_iff₀ hlogpos]
      calc (1 / c) ^ 2 * Real.log (n : ℝ)
          ≤ (1 / c) ^ 2 * (c ^ 2 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogn_le (by positivity)
        _ = Real.sqrt (n : ℝ) := by field_simp [hc_pos.ne']
        _ ≤ (n : ℝ) := hsqrt_le_n
    have h1c : 1 / c ≤ Erdos1104Upper.diFun (n : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at h1
      change 1 / c ≤ Real.sqrt (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ^ 2) at h1
      rwa [Real.sqrt_sq (Real.sqrt_nonneg _)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1c (by positivity : 0 ≤ ε / 5)
    have hmax : (ε / 5) * (1 / c) = max (N₀ : ℝ) 1 := by
      dsimp only [c]
      field_simp [hε.ne']
    have hN₀_max : (N₀ : ℝ) ≤ max (N₀ : ℝ) 1 := le_max_left _ _
    linarith
  set K := Nat.floor ((2 + ε) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))
  have hK_le : (K : ℝ) ≤ (2 + ε) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) :=
    Nat.floor_le (by positivity)
  have hsup_le : (sSup {χ : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = χ} : ℕ) ≤ K := by
    refine csSup_le' ?_
    rintro χ ⟨G, htf, hchr⟩
    obtain ⟨k, hGcol, hk_le⟩ := hcol_bound n G htf
    simp only [hn_not_lt, ↓reduceIte] at hk_le
    have hdi_nn : 0 ≤ Erdos1104Upper.diFun (n : ℝ) := Real.sqrt_nonneg _
    have hk_bound : (k : ℝ) ≤ (2 + ε) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
      rw [mul_div_assoc, ← hdi_eq]
      nlinarith
    have hk_le_K : k ≤ K := Nat.le_floor hk_bound
    have hGcolK : G.Colorable K := hGcol.mono hk_le_K
    have hchr_le : G.chromaticNumber ≤ (K : ℕ∞) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hGcolK
    rw [hchr] at hchr_le
    exact_mod_cast hchr_le
  have hsup_leR : ((sSup {χ : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = χ} : ℕ) : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast hsup_le
  exact hsup_leR.trans hK_le


-- MERGED VERIFIED STEP Erdos1013.erdos_1013.variants.lower.R1.H2

/-!
Step H2 of Erdos1013.erdos_1013.variants.lower.R1: triangle-free graphs of every
chromatic number. For k at least two this is the Mycielski construction from
FormalConjecturesForMathlib (SimpleGraph.exists_cliqueNum_eq_two_chromaticNumber_eq);
for k = 1 the edgeless graph on one vertex works.
-/

theorem OMA.msl_closed_H2 : OMA.R_Erdos1013_erdos_1013_variants_lower_R1.H2 := by
  unfold OMA.R_Erdos1013_erdos_1013_variants_lower_R1.H2
  intro k hk
  rcases Nat.lt_or_ge k 2 with h | h
  · have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨1, ⊥, SimpleGraph.cliqueFree_bot (by norm_num), ?_⟩
    exact_mod_cast (SimpleGraph.chromaticNumber_bot (V := Fin 1))
  · obtain ⟨n, G, hω, hχ⟩ := SimpleGraph.exists_cliqueNum_eq_two_chromaticNumber_eq k h
    refine ⟨n, G, ?_, hχ⟩
    intro s hs
    have h3 := hs.isClique.card_le_cliqueNum
    rw [hs.card_eq, hω] at h3
    omega


-- MERGED VERIFIED STEP Erdos1013.erdos_1013.variants.lower.R1.H3

/-! The infimum `h₃(k)` of a nonempty set of naturals is attained by a triangle-free graph on
`h₃(k)` vertices with chromatic number `k`. Its chromatic number is at most its number of
vertices, and `k` belongs to the set whose supremum is taken, which is bounded by `h₃(k)`. -/

open SimpleGraph

theorem OMA.msl_closed_H3 : OMA.R_Erdos1013_erdos_1013_variants_lower_R1.H3 := by
  intro k _ hex
  have hne : {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}.Nonempty :=
    hex
  obtain ⟨G, hG3, hGχ⟩ := Nat.sInf_mem hne
  have hle : k ≤ Erdos1013.h3 k := by
    have h := G.chromaticNumber_le_card
    rw [hGχ, Fintype.card_fin] at h
    exact_mod_cast h
  refine ⟨hle, ?_⟩
  have hbdd : BddAbove {χ : ℕ | ∃ G : SimpleGraph (Fin (Erdos1013.h3 k)),
      G.CliqueFree 3 ∧ G.chromaticNumber = χ} := by
    refine ⟨Erdos1013.h3 k, ?_⟩
    rintro χ ⟨H, _, hH⟩
    have h := H.chromaticNumber_le_card
    rw [hH, Fintype.card_fin] at h
    exact_mod_cast h
  exact le_csSup hbdd ⟨G, hG3, hGχ⟩


-- MERGED VERIFIED STEP Erdos1013.erdos_1013.variants.lower.R1.H4

/-! Take δ = ε / 2. If ε ≥ 1/2 the left side is nonpositive. Otherwise n ≥ 2 (for n ≤ 1
the bound on k is 0), and squaring gives k^2 log n ≤ (2 + δ)^2 n. Then
n ≥ k^2 log 2 / (2 + δ)^2, hence log n ≥ 2 log k - c₀ ≥ (2 - 2ε) log k for large k, and
(1/2 - ε) (2 + δ)^2 ≤ 2 - 2ε finishes the estimate. -/

theorem OMA.msl_closed_H4 : OMA.R_Erdos1013_erdos_1013_variants_lower_R1.H4 := by
  intro ε hε
  refine ⟨ε / 2, by positivity, ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 2 * Real.log (2 + ε / 2) - Real.log (Real.log 2) :=
    ⟨_, rfl⟩
  have tlog : Filter.Tendsto (fun k : ℕ => Real.log (k:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tlog.eventually_ge_atTop (max 0 (c0 / (2 * ε))),
    Filter.eventually_ge_atTop 1] with k h1 hk1 n hkn
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (k:ℝ) := ⟨_, rfl⟩
  rw [← hL] at h1 ⊢
  have hL0 : 0 ≤ L := le_trans (le_max_left _ _) h1
  have hLc : c0 / (2 * ε) ≤ L := le_trans (le_max_right _ _) h1
  have hc0L : c0 ≤ 2 * ε * L := by
    rw [div_le_iff₀ (by positivity)] at hLc
    linarith
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hk2 : (0:ℝ) ≤ (k:ℝ) ^ 2 := by positivity
  by_cases hεhalf : 1 / 2 ≤ ε
  · have h0 : (1 / 2 - ε) * (k:ℝ) ^ 2 * L ≤ 0 := by
      have e1 : (1 / 2 - ε) * ((k:ℝ) ^ 2 * L) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hk2 hL0)
      linarith
    exact h0.trans (Nat.cast_nonneg n)
  · have hεlt : ε < 1 / 2 := not_le.1 hεhalf
    by_cases hn : n ≤ 1
    · exfalso
      have hlog : Real.log (n:ℝ) ≤ 0 := by
        apply Real.log_nonpos (Nat.cast_nonneg n)
        exact_mod_cast hn
      rw [Real.sqrt_eq_zero_of_nonpos hlog, div_zero] at hkn
      linarith
    · have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      obtain ⟨ln, hln⟩ : ∃ ln, ln = Real.log (n:ℝ) := ⟨_, rfl⟩
      rw [← hln] at hkn
      have hlnpos : 0 < ln := by
        rw [hln]
        exact Real.log_pos (by linarith)
      have hln2 : Real.log 2 ≤ ln := by
        rw [hln]
        exact Real.log_le_log (by norm_num) hn2
      have hs : 0 < Real.sqrt ln := Real.sqrt_pos.2 hlnpos
      rw [le_div_iff₀ hs] at hkn
      have hsq : (k:ℝ) ^ 2 * ln ≤ (2 + ε / 2) ^ 2 * n := by
        have e := pow_le_pow_left₀ (by positivity) hkn 2
        rwa [mul_pow, mul_pow, Real.sq_sqrt hlnpos.le, Real.sq_sqrt (Nat.cast_nonneg n)] at e
      have hApos : (0:ℝ) < (2 + ε / 2) ^ 2 := by positivity
      have hnlow : (k:ℝ) ^ 2 * Real.log 2 / (2 + ε / 2) ^ 2 ≤ n := by
        rw [div_le_iff₀ hApos]
        have e1 : (k:ℝ) ^ 2 * Real.log 2 ≤ (k:ℝ) ^ 2 * ln :=
          mul_le_mul_of_nonneg_left hln2 hk2
        linarith
      have hkpos : (0:ℝ) < k := by linarith
      have hlow_pos : (0:ℝ) < (k:ℝ) ^ 2 * Real.log 2 / (2 + ε / 2) ^ 2 := by positivity
      have hlogn : 2 * L - c0 ≤ ln := by
        have e := Real.log_le_log hlow_pos hnlow
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) hl2.ne', Real.log_pow, Real.log_pow, ← hL, ← hln] at e
        push_cast at e
        rw [hc0]
        linarith
      have hln' : (2 - 2 * ε) * L ≤ ln := by linarith
      have e2 : (k:ℝ) ^ 2 * ((2 - 2 * ε) * L) ≤ (k:ℝ) ^ 2 * ln :=
        mul_le_mul_of_nonneg_left hln' hk2
      have hpoly : (1 / 2 - ε) * (2 + ε / 2) ^ 2 ≤ 2 - 2 * ε := by
        nlinarith [sq_nonneg ε, pow_pos hε 3]
      have hk2L : 0 ≤ (k:ℝ) ^ 2 * L := mul_nonneg hk2 hL0
      have e3 := mul_le_mul_of_nonneg_right hpoly hk2L
      have e4 : (2 + ε / 2) ^ 2 * ((1 / 2 - ε) * (k:ℝ) ^ 2 * L) ≤ (2 + ε / 2) ^ 2 * n := by
        nlinarith
      exact le_of_mul_le_mul_left e4 hApos


theorem OMA.solution : type_of% @Erdos1013.erdos_1013.variants.lower := by
  exact OMA.R_Erdos1013_erdos_1013_variants_lower_R1.main OMA.msl_closed_H1 OMA.msl_closed_H2 OMA.msl_closed_H3 OMA.msl_closed_H4


namespace OMA.Erdos1013Opus

/-- reciprocal Bernoulli inequality: (1 + t s)(1 - s)^t ≤ 1 for s ∈ [0,1]. -/
lemma recip_bernoulli_one (t : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 + (t : ℝ) * s) * (1 - s) ^ t ≤ 1 := by
  induction t with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ (1 - s) ^ n := pow_nonneg (by linarith) n
    have h2 : (1 - s) * (1 + ((n + 1 : ℕ) : ℝ) * s) ≤ 1 + (n : ℝ) * s := by
      push_cast
      have : 0 ≤ ((n : ℝ) + 1) * s ^ 2 := mul_nonneg (by positivity) (sq_nonneg s)
      nlinarith
    calc (1 + ((n + 1 : ℕ) : ℝ) * s) * (1 - s) ^ (n + 1)
        = ((1 - s) * (1 + ((n + 1 : ℕ) : ℝ) * s)) * (1 - s) ^ n := by ring
      _ ≤ (1 + (n : ℝ) * s) * (1 - s) ^ n := mul_le_mul_of_nonneg_right h2 h1
      _ ≤ 1 := ih

/-- reciprocal Bernoulli inequality: (1 - t u)(1 + u)^t ≤ 1 for u ≥ 0, t u ≤ 1. -/
lemma recip_bernoulli_two (t : ℕ) (u : ℝ) (hu0 : 0 ≤ u) (htu : (t : ℝ) * u ≤ 1) :
    (1 - (t : ℝ) * u) * (1 + u) ^ t ≤ 1 := by
  induction t with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ (1 + u) ^ n := pow_nonneg (by linarith) n
    have hn : (n : ℝ) * u ≤ 1 := by push_cast at htu; nlinarith
    have h2 : (1 - ((n + 1 : ℕ) : ℝ) * u) * (1 + u) ≤ 1 - (n : ℝ) * u := by
      push_cast
      have : 0 ≤ ((n : ℝ) + 1) * u ^ 2 := mul_nonneg (by positivity) (sq_nonneg u)
      nlinarith
    calc (1 - ((n + 1 : ℕ) : ℝ) * u) * (1 + u) ^ (n + 1)
        = ((1 - ((n + 1 : ℕ) : ℝ) * u) * (1 + u)) * (1 + u) ^ n := by ring
      _ ≤ (1 - (n : ℝ) * u) * (1 + u) ^ n := mul_le_mul_of_nonneg_right h2 h1
      _ ≤ 1 := ih hn


/-- tangent inequality, right branch (substitution y = a + (1-a) s, s ∈ [0,1]). -/
lemma tangent_right (t : ℕ) (a s : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hta : ((t : ℝ) + 1) * a ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (a + (1 - a) * s) * (1 - s) ^ t ≤ a + (1 - ((t : ℝ) + 1) * a) * s := by
  have hP : 0 ≤ (1 - s) ^ t := pow_nonneg (by linarith) t
  have hB := recip_bernoulli_one t s hs0 hs1
  have hX : 0 ≤ a + (1 - a) * s := by nlinarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hpos : 0 < 1 + (t : ℝ) * s := by nlinarith
  have key : (a + (1 - a) * s) * (1 - s) ^ t * (1 + (t : ℝ) * s)
      ≤ (a + (1 - ((t : ℝ) + 1) * a) * s) * (1 + (t : ℝ) * s) := by
    have e1 : (a + (1 - a) * s) * (1 - s) ^ t * (1 + (t : ℝ) * s)
        = (a + (1 - a) * s) * ((1 + (t : ℝ) * s) * (1 - s) ^ t) := by ring
    have e2 : (a + (1 - ((t : ℝ) + 1) * a) * s) * (1 + (t : ℝ) * s)
        = (a + (1 - a) * s) + (t : ℝ) * (1 - ((t : ℝ) + 1) * a) * s ^ 2 := by ring
    rw [e1, e2]
    have h3 : (a + (1 - a) * s) * ((1 + (t : ℝ) * s) * (1 - s) ^ t) ≤ (a + (1 - a) * s) * 1 :=
      mul_le_mul_of_nonneg_left hB hX
    have h4 : 0 ≤ (t : ℝ) * (1 - ((t : ℝ) + 1) * a) * s ^ 2 := by
      apply mul_nonneg (mul_nonneg ht0 (by linarith)) (sq_nonneg s)
    linarith
  exact le_of_mul_le_mul_right key hpos

/-- tangent inequality, left branch (substitution y = a - (1-a) u, u ≥ 0, y ≥ 0). -/
lemma tangent_left (t : ℕ) (a u : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hta : ((t : ℝ) + 1) * a ≤ 1) (hu0 : 0 ≤ u) (hy : (1 - a) * u ≤ a) :
    (a - (1 - a) * u) * (1 + u) ^ t ≤ a - (1 - ((t : ℝ) + 1) * a) * u := by
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hQ : 0 ≤ (1 + u) ^ t := pow_nonneg (by linarith) t
  have hY : 0 ≤ a - (1 - a) * u := by linarith
  -- t u ≤ 1
  have htu : (t : ℝ) * u ≤ 1 := by
    rcases lt_or_eq_of_le ha1 with h | h
    · have h1a : 0 < 1 - a := by linarith
      have : (1 - a) * ((t : ℝ) * u) ≤ (1 - a) * 1 := by nlinarith
      exact le_of_mul_le_mul_left this h1a
    · subst h
      have : (t : ℝ) = 0 := by nlinarith
      rw [this]; norm_num
  have hB := recip_bernoulli_two t u hu0 htu
  rcases lt_or_eq_of_le htu with hlt | heq
  · have hpos : 0 < 1 - (t : ℝ) * u := by linarith
    have key : (a - (1 - a) * u) * (1 + u) ^ t * (1 - (t : ℝ) * u)
        ≤ (a - (1 - ((t : ℝ) + 1) * a) * u) * (1 - (t : ℝ) * u) := by
      have e1 : (a - (1 - a) * u) * (1 + u) ^ t * (1 - (t : ℝ) * u)
          = (a - (1 - a) * u) * ((1 - (t : ℝ) * u) * (1 + u) ^ t) := by ring
      have e2 : (a - (1 - ((t : ℝ) + 1) * a) * u) * (1 - (t : ℝ) * u)
          = (a - (1 - a) * u) + (t : ℝ) * (1 - ((t : ℝ) + 1) * a) * u ^ 2 := by ring
      rw [e1, e2]
      have h3 : (a - (1 - a) * u) * ((1 - (t : ℝ) * u) * (1 + u) ^ t) ≤ (a - (1 - a) * u) * 1 :=
        mul_le_mul_of_nonneg_left hB hY
      have h4 : 0 ≤ (t : ℝ) * (1 - ((t : ℝ) + 1) * a) * u ^ 2 := by
        apply mul_nonneg (mul_nonneg ht0 (by linarith)) (sq_nonneg u)
      linarith
    exact le_of_mul_le_mul_right key hpos
  · -- t u = 1 forces a - (1-a) u = 0
    have hY0 : a - (1 - a) * u = 0 := by nlinarith
    rw [hY0, zero_mul]
    nlinarith

/-- tangent-line inequality for h(y) = y (1-y)^t at a point a ≤ 1/(t+1) (multiplied by 1-a). -/
lemma tangent_line (t : ℕ) (a y : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hta : ((t : ℝ) + 1) * a ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 - a) * (y * (1 - y) ^ t)
      ≤ (1 - a) * (a * (1 - a) ^ t) + (1 - a) ^ t * (1 - ((t : ℝ) + 1) * a) * (y - a) := by
  have h1a : 0 < 1 - a := by linarith
  have hpow : 0 ≤ (1 - a) ^ t := pow_nonneg h1a.le t
  rcases le_total a y with hay | hya
  · set s := (y - a) / (1 - a) with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith) h1a.le
    have hs1 : s ≤ 1 := by rw [hs, div_le_one h1a]; linarith
    have hyS : y = a + (1 - a) * s := by rw [hs]; field_simp; ring
    have h1y : 1 - y = (1 - a) * (1 - s) := by rw [hyS]; ring
    have T := tangent_right t a s ha0 ha1.le hta hs0 hs1
    rw [h1y, mul_pow]
    have : (1 - a) * (y * ((1 - a) ^ t * (1 - s) ^ t))
        = (1 - a) * (1 - a) ^ t * ((a + (1 - a) * s) * (1 - s) ^ t) := by rw [hyS]; ring
    rw [this]
    have hya' : y - a = (1 - a) * s := by rw [hyS]; ring
    rw [hya']
    have hc : 0 ≤ (1 - a) * (1 - a) ^ t := mul_nonneg h1a.le hpow
    calc (1 - a) * (1 - a) ^ t * ((a + (1 - a) * s) * (1 - s) ^ t)
        ≤ (1 - a) * (1 - a) ^ t * (a + (1 - ((t : ℝ) + 1) * a) * s) :=
          mul_le_mul_of_nonneg_left T hc
      _ = (1 - a) * (a * (1 - a) ^ t) + (1 - a) ^ t * (1 - ((t : ℝ) + 1) * a) * ((1 - a) * s) := by
          ring
  · set u := (a - y) / (1 - a) with hu
    have hu0 : 0 ≤ u := div_nonneg (by linarith) h1a.le
    have hyU : y = a - (1 - a) * u := by rw [hu]; field_simp; ring
    have hyu : (1 - a) * u ≤ a := by nlinarith
    have h1y : 1 - y = (1 - a) * (1 + u) := by rw [hyU]; ring
    have T := tangent_left t a u ha0 ha1.le hta hu0 hyu
    rw [h1y, mul_pow]
    have : (1 - a) * (y * ((1 - a) ^ t * (1 + u) ^ t))
        = (1 - a) * (1 - a) ^ t * ((a - (1 - a) * u) * (1 + u) ^ t) := by rw [hyU]; ring
    rw [this]
    have hya' : y - a = -((1 - a) * u) := by rw [hyU]; ring
    rw [hya']
    have hc : 0 ≤ (1 - a) * (1 - a) ^ t := mul_nonneg h1a.le hpow
    calc (1 - a) * (1 - a) ^ t * ((a - (1 - a) * u) * (1 + u) ^ t)
        ≤ (1 - a) * (1 - a) ^ t * (a - (1 - ((t : ℝ) + 1) * a) * u) :=
          mul_le_mul_of_nonneg_left T hc
      _ = (1 - a) * (a * (1 - a) ^ t) + (1 - a) ^ t * (1 - ((t : ℝ) + 1) * a) * (-((1 - a) * u)) := by
          ring


/-- monotonicity of h(y) = y (1-y)^t on [0, 1/(t+1)] (from the tangent line at the larger point). -/
lemma h_mono (t : ℕ) (x y : ℝ) (hx0 : 0 ≤ x) (hxy : x ≤ y) (hty : ((t : ℝ) + 1) * y ≤ 1)
    (ht : 1 ≤ t) : x * (1 - x) ^ t ≤ y * (1 - y) ^ t := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hy0 : 0 ≤ y := le_trans hx0 hxy
  have hy1 : y < 1 := by nlinarith
  have hx1 : x ≤ 1 := by linarith
  have h1y : 0 < 1 - y := by linarith
  have T := tangent_line t y x hy0 hy1 hty hx0 hx1
  have hc : (1 - y) ^ t * (1 - ((t : ℝ) + 1) * y) * (x - y) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact mul_nonneg (pow_nonneg h1y.le t) (by linarith)
    · linarith
  have : (1 - y) * (x * (1 - x) ^ t) ≤ (1 - y) * (y * (1 - y) ^ t) := by linarith
  exact le_of_mul_le_mul_left this h1y

/-- AVERAGING LEMMA (core of Lemma C): if 0 ≤ ω_i ≤ 1 and (t+1) Σ ω ≤ N = |S|, then
    Σ ω_i (1 - ω_i)^t ≤ W (1 - W/N)^t with W = Σ ω_i. -/
theorem averaging {ι : Type*} (S : Finset ι) (t : ℕ) (ω : ι → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ ω i) (h1 : ∀ i ∈ S, ω i ≤ 1) (hN : 0 < (S.card : ℝ)) (ht : 1 ≤ t)
    (hW : ((t : ℝ) + 1) * (∑ i ∈ S, ω i) ≤ S.card) :
    ∑ i ∈ S, ω i * (1 - ω i) ^ t
      ≤ (∑ i ∈ S, ω i) * (1 - (∑ i ∈ S, ω i) / S.card) ^ t := by
  set W := ∑ i ∈ S, ω i with hWdef
  set N := (S.card : ℝ) with hNdef
  set a := W / N with ha
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hW0 : 0 ≤ W := Finset.sum_nonneg h0
  have ha0 : 0 ≤ a := div_nonneg hW0 hN.le
  have hta : ((t : ℝ) + 1) * a ≤ 1 := by
    rw [ha, ← mul_div_assoc, div_le_one hN]; exact hW
  have ha1 : a < 1 := by nlinarith
  have h1a : 0 < 1 - a := by linarith
  have hNa : N * a = W := by rw [ha]; field_simp
  set c := (1 - a) ^ t * (1 - ((t : ℝ) + 1) * a) with hc
  have each : ∀ i ∈ S, (1 - a) * (ω i * (1 - ω i) ^ t)
      ≤ (1 - a) * (a * (1 - a) ^ t) + c * (ω i - a) := by
    intro i hi
    exact tangent_line t a (ω i) ha0 ha1 hta (h0 i hi) (h1 i hi)
  have hsum := Finset.sum_le_sum each
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [← hNdef, ← hWdef] at hsum
  have hz : W - N * a = 0 := by rw [hNa]; ring
  rw [hz, mul_zero, add_zero] at hsum
  have : (1 - a) * (∑ i ∈ S, ω i * (1 - ω i) ^ t) ≤ (1 - a) * (W * (1 - a) ^ t) := by
    calc (1 - a) * (∑ i ∈ S, ω i * (1 - ω i) ^ t) ≤ N * ((1 - a) * (a * (1 - a) ^ t)) := hsum
      _ = (1 - a) * ((N * a) * (1 - a) ^ t) := by ring
      _ = (1 - a) * (W * (1 - a) ^ t) := by rw [hNa]
  exact le_of_mul_le_mul_left this h1a


/-- double counting over an undirected graph: Σ_v σ_v Σ_{w ~ v} f w = Σ_w (Σ_{v ~ w} σ_v) f w. -/
lemma swap_sum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ f : V → ℝ) :
    ∑ v, σ v * ∑ w ∈ G.neighborFinset v, f w
      = ∑ w, (∑ u ∈ G.neighborFinset w, σ u) * f w := by
  simp only [SimpleGraph.neighborFinset_eq_filter, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : G.Adj v w
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]; ring

/-- BEST-RESPONSE BOUND (heart of Lemma C). For any graph with max degree ≤ Δ on N vertices, any
probability vector σ on V and t ≥ 1 with (t+1) Δ ≤ N: if centres are drawn from p = σ, the
σ-average of the expected uncovered degrees  Σ_v σ_v Σ_{w ~ v} (1 - σ(N(w)))^t  is at most
Δ (1 - Δ/N)^t. (With Sion's minimax theorem this yields one p that is good for every v.) -/
theorem best_response_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : V → ℝ) (hσ0 : ∀ v, 0 ≤ σ v) (hσ1 : ∑ v, σ v = 1)
    (t : ℕ) (ht : 1 ≤ t) (Δ : ℝ) (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ)
    (hΔ : ((t : ℝ) + 1) * Δ ≤ Fintype.card V) :
    ∑ v, σ v * ∑ w ∈ G.neighborFinset v, (1 - ∑ u ∈ G.neighborFinset w, σ u) ^ t
      ≤ Δ * (1 - Δ / Fintype.card V) ^ t := by
  set nb : V → ℝ := fun w => ∑ u ∈ G.neighborFinset w, σ u with hnb
  rw [swap_sum G σ (fun w => (1 - nb w) ^ t)]
  have hnb0 : ∀ w, 0 ≤ nb w := fun w => Finset.sum_nonneg (fun u _ => hσ0 u)
  have hnb1 : ∀ w, nb w ≤ 1 := by
    intro w
    rw [← hσ1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => hσ0 u)
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hσ1
  have hN : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  set W := ∑ w, nb w with hW
  -- W = Σ_v σ_v deg v ≤ Δ
  have hWdeg : W = ∑ v, σ v * (G.degree v : ℝ) := by
    have := swap_sum G σ (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at this
    rw [hW]
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at this
    rw [this]
  have hWΔ : W ≤ Δ := by
    rw [hWdeg]
    calc ∑ v, σ v * (G.degree v : ℝ) ≤ ∑ v, σ v * Δ :=
          Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hdeg v) (hσ0 v))
      _ = Δ := by rw [← Finset.sum_mul, hσ1, one_mul]
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun w _ => hnb0 w)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hWN : ((t : ℝ) + 1) * W ≤ (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]; nlinarith
  have hcard : ((Finset.univ : Finset V).card : ℝ) = Fintype.card V := by rw [Finset.card_univ]
  have A := averaging Finset.univ t nb (fun i _ => hnb0 i) (fun i _ => hnb1 i)
    (by rw [hcard]; exact hN) ht hWN
  rw [hcard] at A
  -- monotonicity
  set N := (Fintype.card V : ℝ) with hNdef
  have hmono := h_mono t (W / N) (Δ / N) (div_nonneg hW0 hN.le)
    (div_le_div_of_nonneg_right hWΔ hN.le)
    (by rw [← mul_div_assoc, div_le_one hN]; exact hΔ) ht
  have e1 : W * (1 - W / N) ^ t = N * (W / N * (1 - W / N) ^ t) := by field_simp
  have e2 : Δ * (1 - Δ / N) ^ t = N * (Δ / N * (1 - Δ / N) ^ t) := by field_simp
  calc ∑ w, nb w * (1 - nb w) ^ t ≤ W * (1 - W / N) ^ t := A
    _ = N * (W / N * (1 - W / N) ^ t) := e1
    _ ≤ N * (Δ / N * (1 - Δ / N) ^ t) := mul_le_mul_of_nonneg_left hmono hN.le
    _ = Δ * (1 - Δ / N) ^ t := e2.symm


/-- σ-weighted expected uncovered degree (up to the i.i.d. product formula) for centre law p. -/
noncomputable def objF {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (p σ : V → ℝ) : ℝ :=
  ∑ v, σ v * ∑ w ∈ G.neighborFinset v, (1 - ∑ u ∈ G.neighborFinset w, p u) ^ t

lemma nbsum_le_one {V : Type*} [Fintype V] (s : Finset V) (x : V → ℝ)
    (hx : x ∈ stdSimplex ℝ V) : ∑ u ∈ s, x u ≤ 1 := by
  rw [← hx.2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => hx.1 u)

lemma objF_convexOn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (σ : V → ℝ) (hσ : σ ∈ stdSimplex ℝ V) :
    ConvexOn ℝ (stdSimplex ℝ V) (fun p => objF G t p σ) := by
  refine ⟨convex_stdSimplex ℝ V, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [objF, smul_eq_mul]
  have pw : ∀ w : V, (1 - ∑ u ∈ G.neighborFinset w, (a • x + b • y) u) ^ t
      ≤ a * (1 - ∑ u ∈ G.neighborFinset w, x u) ^ t + b * (1 - ∑ u ∈ G.neighborFinset w, y u) ^ t := by
    intro w
    have e : 1 - ∑ u ∈ G.neighborFinset w, (a • x + b • y) u
        = a • (1 - ∑ u ∈ G.neighborFinset w, x u) + b • (1 - ∑ u ∈ G.neighborFinset w, y u) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have : a + b = 1 := hab
      linear_combination (-1 : ℝ) * this
    rw [e]
    have h1 : (1 - ∑ u ∈ G.neighborFinset w, x u) ∈ Set.Ici (0 : ℝ) :=
      Set.mem_Ici.2 (by linarith [nbsum_le_one (G.neighborFinset w) x hx])
    have h2 : (1 - ∑ u ∈ G.neighborFinset w, y u) ∈ Set.Ici (0 : ℝ) :=
      Set.mem_Ici.2 (by linarith [nbsum_le_one (G.neighborFinset w) y hy])
    have := (convexOn_pow (𝕜 := ℝ) t).2 h1 h2 ha hb hab
    simpa only [smul_eq_mul] using this
  calc ∑ v, σ v * ∑ w ∈ G.neighborFinset v, (1 - ∑ u ∈ G.neighborFinset w, (a • x + b • y) u) ^ t
      ≤ ∑ v, σ v * ∑ w ∈ G.neighborFinset v,
          (a * (1 - ∑ u ∈ G.neighborFinset w, x u) ^ t
            + b * (1 - ∑ u ∈ G.neighborFinset w, y u) ^ t) := by
        apply Finset.sum_le_sum; intro v _
        apply mul_le_mul_of_nonneg_left _ (hσ.1 v)
        exact Finset.sum_le_sum (fun w _ => pw w)
    _ = a * ∑ v, σ v * ∑ w ∈ G.neighborFinset v, (1 - ∑ u ∈ G.neighborFinset w, x u) ^ t
        + b * ∑ v, σ v * ∑ w ∈ G.neighborFinset v, (1 - ∑ u ∈ G.neighborFinset w, y u) ^ t := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v _
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

lemma objF_concaveOn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (p : V → ℝ) :
    ConcaveOn ℝ (stdSimplex ℝ V) (fun σ => objF G t p σ) := by
  refine ⟨convex_stdSimplex ℝ V, ?_⟩
  intro x _ y _ a b _ _ _
  apply le_of_eq
  simp only [objF, smul_eq_mul, Pi.add_apply, Pi.smul_apply, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

/-- LEMMA C (minimax covering lemma), fully formal. For any graph on N vertices with max degree ≤ Δ
and t ≥ 1 with (t+1) Δ ≤ N, there is ONE probability vector p on V such that for EVERY vertex v
  Σ_{w ~ v} (1 - p(N(w)))^t ≤ Δ (1 - Δ/N)^t,
i.e. if t centres are drawn i.i.d. from p, every vertex has expected uncovered degree at most
Δ (1 - Δ/N)^t, the value for a Δ-regular graph with uniform centres. -/
theorem lemmaC {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (ht : 1 ≤ t) (Δ : ℝ) (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ)
    (hΔ : ((t : ℝ) + 1) * Δ ≤ Fintype.card V) :
    ∃ p ∈ stdSimplex ℝ V, ∀ v, ∑ w ∈ G.neighborFinset v, (1 - ∑ u ∈ G.neighborFinset w, p u) ^ t
      ≤ Δ * (1 - Δ / Fintype.card V) ^ t := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  have ne : (stdSimplex ℝ V).Nonempty := ⟨Pi.single v0 1, single_mem_stdSimplex ℝ v0⟩
  have cX := convex_stdSimplex ℝ V
  have kX : IsCompact (stdSimplex ℝ V) := isCompact_stdSimplex ℝ V
  have hcont1 : ∀ σ : V → ℝ, Continuous (fun p : V → ℝ => objF G t p σ) := by
    intro σ; unfold objF; fun_prop
  have hcont2 : ∀ p : V → ℝ, Continuous (fun σ : V → ℝ => objF G t p σ) := by
    intro p; unfold objF; fun_prop
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn (f := fun p σ => objF G t p σ)
    ne cX kX
    (fun σ _ => (hcont1 σ).continuousOn.lowerSemicontinuousOn)
    (fun σ hσ => (objF_convexOn G t σ hσ).quasiconvexOn)
    cX ne kX
    (fun p _ => (hcont2 p).continuousOn.upperSemicontinuousOn)
    (fun p _ => (objF_concaveOn G t p).quasiconcaveOn)
  refine ⟨a, ha, fun v => ?_⟩
  have h1 : objF G t a (Pi.single v 1) ≤ objF G t b b :=
    hab b hb (Pi.single v 1) (single_mem_stdSimplex ℝ v)
  have h2 : objF G t a (Pi.single v 1)
      = ∑ w ∈ G.neighborFinset v, (1 - ∑ u ∈ G.neighborFinset w, a u) ^ t := by
    simp only [objF, Pi.single_apply]
    simp
  have h3 := best_response_bound G b hb.1 hb.2 t ht Δ hdeg hΔ
  unfold objF at h1
  rw [← h2]
  unfold objF
  linarith


/-- the face of the simplex of vectors supported on T -/
def faceT {V : Type*} [Fintype V] (T : Finset V) : Set (V → ℝ) :=
  {p | p ∈ stdSimplex ℝ V ∧ ∀ v, v ∉ T → p v = 0}

lemma faceT_convex {V : Type*} [Fintype V] (T : Finset V) : Convex ℝ (faceT T) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex ℝ V hx.1 hy.1 ha hb hab, fun v hv => ?_⟩
  simp [hx.2 v hv, hy.2 v hv]

lemma faceT_compact {V : Type*} [Fintype V] (T : Finset V) : IsCompact (faceT T) := by
  have hc : IsClosed {p : V → ℝ | ∀ v, v ∉ T → p v = 0} := by
    have : {p : V → ℝ | ∀ v, v ∉ T → p v = 0} = ⋂ v, ⋂ (_ : v ∉ T), {p | p v = 0} := by
      ext p; simp
    rw [this]
    exact isClosed_iInter (fun v => isClosed_iInter
      (fun _ => isClosed_eq (continuous_apply v) continuous_const))
  have : faceT T = stdSimplex ℝ V ∩ {p : V → ℝ | ∀ v, v ∉ T → p v = 0} := rfl
  rw [this]
  exact (isCompact_stdSimplex ℝ V).inter_right hc

lemma single_mem_faceT {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) {v : V}
    (hv : v ∈ T) : Pi.single v (1 : ℝ) ∈ faceT T := by
  refine ⟨single_mem_stdSimplex ℝ v, fun w hw => ?_⟩
  have : w ≠ v := fun h => hw (h ▸ hv)
  simp [Pi.single_apply, this]

/-- LEMMA C, support-restricted version used in Theorem 2: centres supported on T, guarantee for all v ∈ T. -/
theorem lemmaC_T {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) (hT : T.Nonempty) (t : ℕ) (ht : 1 ≤ t) (Δ : ℝ)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) (hΔ : ((t : ℝ) + 1) * Δ ≤ Fintype.card V) :
    ∃ p ∈ faceT T, ∀ v ∈ T,
      ∑ w ∈ G.neighborFinset v, (1 - ∑ u ∈ G.neighborFinset w, p u) ^ t
        ≤ Δ * (1 - Δ / Fintype.card V) ^ t := by
  obtain ⟨v0, hv0⟩ := hT
  have ne : (faceT T).Nonempty := ⟨Pi.single v0 1, single_mem_faceT T hv0⟩
  have cX := faceT_convex T
  have kX := faceT_compact T
  have hcont1 : ∀ σ : V → ℝ, Continuous (fun p : V → ℝ => objF G t p σ) := by
    intro σ; unfold objF; fun_prop
  have hcont2 : ∀ p : V → ℝ, Continuous (fun σ : V → ℝ => objF G t p σ) := by
    intro p; unfold objF; fun_prop
  have hsub : faceT T ⊆ stdSimplex ℝ V := fun p hp => hp.1
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn (f := fun p σ => objF G t p σ)
    ne cX kX
    (fun σ _ => (hcont1 σ).continuousOn.lowerSemicontinuousOn)
    (fun σ hσ => ((objF_convexOn G t σ hσ.1).subset hsub cX).quasiconvexOn)
    cX ne kX
    (fun p _ => (hcont2 p).continuousOn.upperSemicontinuousOn)
    (fun p _ => ((objF_concaveOn G t p).subset hsub cX).quasiconcaveOn)
  refine ⟨a, ha, fun v hv => ?_⟩
  have h1 : objF G t a (Pi.single v 1) ≤ objF G t b b :=
    hab b hb (Pi.single v 1) (single_mem_faceT T hv)
  have h2 : objF G t a (Pi.single v 1)
      = ∑ w ∈ G.neighborFinset v, (1 - ∑ u ∈ G.neighborFinset w, a u) ^ t := by
    simp only [objF, Pi.single_apply]
    simp
  have h3 := best_response_bound G b hb.1.1 hb.1.2 t ht Δ hdeg hΔ
  unfold objF at h1
  rw [← h2]
  unfold objF
  linarith



open Finset

/-- product weight of a centre sequence -/
noncomputable def wt {V : Type*} {t : ℕ} (p : V → ℝ) (c : Fin t → V) : ℝ := ∏ i, p (c i)

lemma sum_prod_eq {V : Type*} [Fintype V] [DecidableEq V] (t : ℕ) (f : V → ℝ) :
    ∑ c : Fin t → V, ∏ i, f (c i) = (∑ x, f x) ^ t := by
  rw [← Fin.prod_const, Finset.prod_univ_sum]
  simp [Fintype.piFinset_univ]

lemma sum_wt {V : Type*} [Fintype V] [DecidableEq V] (t : ℕ) (p : V → ℝ) (hp : ∑ x, p x = 1) :
    ∑ c : Fin t → V, wt p c = 1 := by
  unfold wt; rw [sum_prod_eq, hp, one_pow]

/-- probability that no centre lands in S -/
lemma sum_wt_avoid {V : Type*} [Fintype V] [DecidableEq V] (t : ℕ) (p : V → ℝ)
    (hp : ∑ x, p x = 1) (S : Finset V) :
    ∑ c : Fin t → V, wt p c * (if ∀ i, c i ∉ S then 1 else 0) = (1 - ∑ x ∈ S, p x) ^ t := by
  have h1 : ∀ c : Fin t → V, wt p c * (if ∀ i, c i ∉ S then (1 : ℝ) else 0)
      = ∏ i, (p (c i) * (if c i ∉ S then 1 else 0)) := by
    intro c
    unfold wt
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∀ i, c i ∉ S
    · rw [if_pos h]; symm; apply Finset.prod_eq_one; intro i _; rw [if_pos (h i)]
    · rw [if_neg h]; push Not at h; obtain ⟨i, hi⟩ := h
      symm; apply Finset.prod_eq_zero (Finset.mem_univ i); rw [if_neg (not_not.mpr hi)]
  rw [Finset.sum_congr rfl (fun c _ => h1 c)]
  rw [sum_prod_eq t (fun x => p x * (if x ∉ S then (1 : ℝ) else 0))]
  congr 1
  have : ∑ x, p x * (if x ∉ S then (1 : ℝ) else 0) = ∑ x, p x - ∑ x ∈ S, p x := by
    rw [← Finset.sum_compl_add_sum S p]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero]
    have hf : (Finset.univ.filter (fun x => x ∉ S)) = Sᶜ := by ext x; simp
    rw [hf]; ring
  rw [this, hp]

/-- y^t - x^t ≤ t (y - x) for 0 ≤ x ≤ y ≤ 1 -/
lemma pow_sub_pow_le_mul (t : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y ^ t - x ^ t ≤ t * (y - x) := by
  induction t with
  | zero => simp
  | succ n ih =>
    have hy0 : 0 ≤ y := le_trans hx hxy
    have hmono : x ^ n ≤ y ^ n := pow_le_pow_left₀ hx hxy n
    have hxn : x ^ n ≤ 1 := pow_le_one₀ hx (le_trans hxy hy)
    have e : y ^ (n + 1) - x ^ (n + 1) = y * (y ^ n - x ^ n) + x ^ n * (y - x) := by ring
    rw [e]
    have h1 : y * (y ^ n - x ^ n) ≤ y ^ n - x ^ n := by
      have : 0 ≤ y ^ n - x ^ n := by linarith
      nlinarith
    have h2 : x ^ n * (y - x) ≤ y - x := by
      have : 0 ≤ y - x := by linarith
      nlinarith
    push_cast
    linarith

/-- covariance bound for two avoidance events -/
lemma cov_bound {V : Type*} [Fintype V] [DecidableEq V] (t : ℕ) (p : V → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) (A B : Finset V) :
    (1 - ∑ x ∈ A ∪ B, p x) ^ t - (1 - ∑ x ∈ A, p x) ^ t * (1 - ∑ x ∈ B, p x) ^ t
      ≤ t * ∑ x ∈ A ∩ B, p x := by
  have hsub : ∀ S : Finset V, ∑ x ∈ S, p x ≤ 1 := fun S => by
    rw [← hp]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => hp0 x)
  have hnn : ∀ S : Finset V, 0 ≤ ∑ x ∈ S, p x := fun S => Finset.sum_nonneg (fun x _ => hp0 x)
  have hui : ∑ x ∈ A ∪ B, p x + ∑ x ∈ A ∩ B, p x = ∑ x ∈ A, p x + ∑ x ∈ B, p x :=
    Finset.sum_union_inter
  have ha1 := hsub A; have hb1 := hsub B; have hu1 := hsub (A ∪ B)
  have ha0 := hnn A; have hb0 := hnn B; have hc0 := hnn (A ∩ B); have hu0 := hnn (A ∪ B)
  set a := ∑ x ∈ A, p x
  set b := ∑ x ∈ B, p x
  set c := ∑ x ∈ A ∩ B, p x
  set u := ∑ x ∈ A ∪ B, p x
  set y := 1 - u
  set x := (1 - a) * (1 - b)
  have hx0 : 0 ≤ x := mul_nonneg (by linarith) (by linarith)
  have hy0 : 0 ≤ y := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hx1 : x ≤ 1 := by nlinarith
  have hyx : y ≤ x + c := by nlinarith
  rw [← mul_pow]
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rcases le_total x y with hxy | hyx'
  · have := pow_sub_pow_le_mul t x y hx0 hxy hy1
    nlinarith
  · have : y ^ t ≤ x ^ t := pow_le_pow_left₀ hy0 hyx' t
    nlinarith


section Uncovered
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- indicator that w is not covered by the centres c (no centre in N(w)) -/
noncomputable def indU {t : ℕ} (c : Fin t → V) (w : V) : ℝ :=
  if ∀ i, c i ∉ G.neighborFinset w then 1 else 0

/-- number of uncovered neighbours of v -/
noncomputable def unc {t : ℕ} (c : Fin t → V) (v : V) : ℝ :=
  ∑ w ∈ G.neighborFinset v, indU G c w

lemma indU_mul {t : ℕ} (c : Fin t → V) (w w' : V) :
    indU G c w * indU G c w'
      = if ∀ i, c i ∉ G.neighborFinset w ∪ G.neighborFinset w' then 1 else 0 := by
  unfold indU
  have key : (∀ i, c i ∉ G.neighborFinset w ∪ G.neighborFinset w')
      ↔ (∀ i, c i ∉ G.neighborFinset w) ∧ (∀ i, c i ∉ G.neighborFinset w') := by
    constructor
    · intro h
      exact ⟨fun i hi => h i (Finset.mem_union_left _ hi),
        fun i hi => h i (Finset.mem_union_right _ hi)⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases Finset.mem_union.1 hi with h | h
      · exact h1 i h
      · exact h2 i h
  by_cases h1 : ∀ i, c i ∉ G.neighborFinset w <;> by_cases h2 : ∀ i, c i ∉ G.neighborFinset w'
  · rw [if_pos h1, if_pos h2, if_pos (key.2 ⟨h1, h2⟩)]; ring
  · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (key.1 h).2)]; ring
  · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]; ring
  · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]; ring

lemma E_indU (t : ℕ) (p : V → ℝ) (hp : ∑ x, p x = 1) (w : V) :
    ∑ c : Fin t → V, wt p c * indU G c w = (1 - ∑ x ∈ G.neighborFinset w, p x) ^ t :=
  sum_wt_avoid t p hp _

lemma E_unc (t : ℕ) (p : V → ℝ) (hp : ∑ x, p x = 1) (v : V) :
    ∑ c : Fin t → V, wt p c * unc G c v
      = ∑ w ∈ G.neighborFinset v, (1 - ∑ x ∈ G.neighborFinset w, p x) ^ t := by
  unfold unc
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun w _ => E_indU G t p hp w)

lemma E_unc_sq (t : ℕ) (p : V → ℝ) (hp : ∑ x, p x = 1) (v : V) :
    ∑ c : Fin t → V, wt p c * unc G c v ^ 2
      = ∑ w ∈ G.neighborFinset v, ∑ w' ∈ G.neighborFinset v,
          (1 - ∑ x ∈ G.neighborFinset w ∪ G.neighborFinset w', p x) ^ t := by
  have h : ∀ c : Fin t → V, wt p c * unc G c v ^ 2
      = ∑ w ∈ G.neighborFinset v, ∑ w' ∈ G.neighborFinset v, wt p c * (indU G c w * indU G c w') := by
    intro c
    rw [unc, sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun c _ => h c), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w' _
  simp only [indU_mul]
  exact sum_wt_avoid t p hp _

/-- second moment about the mean -/
lemma var_unc (t : ℕ) (p : V → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) (v : V) :
    ∑ c : Fin t → V, wt p c * (unc G c v
        - ∑ w ∈ G.neighborFinset v, (1 - ∑ x ∈ G.neighborFinset w, p x) ^ t) ^ 2
      ≤ t * ∑ w ∈ G.neighborFinset v, ∑ w' ∈ G.neighborFinset v,
          ∑ x ∈ G.neighborFinset w ∩ G.neighborFinset w', p x := by
  set m := ∑ w ∈ G.neighborFinset v, (1 - ∑ x ∈ G.neighborFinset w, p x) ^ t with hm
  have expand : ∑ c : Fin t → V, wt p c * (unc G c v - m) ^ 2
      = ∑ c : Fin t → V, wt p c * unc G c v ^ 2 - 2 * m * ∑ c : Fin t → V, wt p c * unc G c v
        + m ^ 2 * ∑ c : Fin t → V, wt p c := by
    calc ∑ c : Fin t → V, wt p c * (unc G c v - m) ^ 2
        = ∑ c : Fin t → V, (wt p c * unc G c v ^ 2 - 2 * m * (wt p c * unc G c v)
            + m ^ 2 * wt p c) := Finset.sum_congr rfl (fun c _ => by ring)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [expand, E_unc_sq G t p hp v, E_unc G t p hp v, sum_wt t p hp, ← hm]
  have msq : m ^ 2 = ∑ w ∈ G.neighborFinset v, ∑ w' ∈ G.neighborFinset v,
      (1 - ∑ x ∈ G.neighborFinset w, p x) ^ t * (1 - ∑ x ∈ G.neighborFinset w', p x) ^ t := by
    rw [hm, sq, Finset.sum_mul_sum]
  have : ∑ w ∈ G.neighborFinset v, ∑ w' ∈ G.neighborFinset v,
          (1 - ∑ x ∈ G.neighborFinset w ∪ G.neighborFinset w', p x) ^ t - 2 * m * m + m ^ 2 * 1
      = ∑ w ∈ G.neighborFinset v, ∑ w' ∈ G.neighborFinset v,
          ((1 - ∑ x ∈ G.neighborFinset w ∪ G.neighborFinset w', p x) ^ t
            - (1 - ∑ x ∈ G.neighborFinset w, p x) ^ t * (1 - ∑ x ∈ G.neighborFinset w', p x) ^ t) := by
    have e2 : 2 * m * m = 2 * m ^ 2 := by ring
    rw [e2, mul_one, msq]
    simp only [Finset.sum_sub_distrib]
    ring
  rw [this, Finset.mul_sum]
  apply Finset.sum_le_sum; intro w _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro w' _
  exact cov_bound t p hp0 hp _ _

/-- the 4-cycle weight of a vertex: P2(x) = Σ_v |N(x) ∩ N(v)|^2 -/
noncomputable def P2 (x : V) : ℝ :=
  ∑ v, ((G.neighborFinset x ∩ G.neighborFinset v).card : ℝ) ^ 2

lemma double_count (p : V → ℝ) (v : V) :
    ∑ w ∈ G.neighborFinset v, ∑ w' ∈ G.neighborFinset v,
        ∑ x ∈ G.neighborFinset w ∩ G.neighborFinset w', p x
      = ∑ x, p x * ((G.neighborFinset x ∩ G.neighborFinset v).card : ℝ) ^ 2 := by
  have h1 : ∀ w w' : V, ∑ x ∈ G.neighborFinset w ∩ G.neighborFinset w', p x
      = ∑ x, p x * ((if G.Adj w x then 1 else 0) * (if G.Adj w' x then 1 else 0)) := by
    intro w w'
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => x ∈ G.neighborFinset w ∩ G.neighborFinset w')]
    have hz : ∑ x ∈ Finset.univ.filter (fun x => ¬ (x ∈ G.neighborFinset w ∩ G.neighborFinset w')),
        p x * ((if G.Adj w x then (1:ℝ) else 0) * (if G.Adj w' x then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
      by_cases h1 : G.Adj w x
      · rw [if_pos h1, if_neg (fun h2 => hx.2 ⟨h1, h2⟩)]; ring
      · rw [if_neg h1]; ring
    rw [hz, add_zero]
    have hf : Finset.univ.filter (fun x => x ∈ G.neighborFinset w ∩ G.neighborFinset w')
        = G.neighborFinset w ∩ G.neighborFinset w' := by ext x; simp
    rw [hf]
    apply Finset.sum_congr rfl; intro x hx
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
    rw [if_pos hx.1, if_pos hx.2]; ring
  simp only [h1]
  have hcard : ∀ x, ((G.neighborFinset x ∩ G.neighborFinset v).card : ℝ)
      = ∑ w ∈ G.neighborFinset v, (if G.Adj w x then 1 else 0) := by
    intro x
    rw [Finset.sum_boole]
    congr 1
    have : (G.neighborFinset v).filter (fun w => G.Adj w x) = G.neighborFinset x ∩ G.neighborFinset v := by
      ext w; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_inter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
    rw [this]
  have rhs : ∑ x, p x * ((G.neighborFinset x ∩ G.neighborFinset v).card : ℝ) ^ 2
      = ∑ x, ∑ w ∈ G.neighborFinset v, ∑ w' ∈ G.neighborFinset v,
          p x * ((if G.Adj w x then (1:ℝ) else 0) * (if G.Adj w' x then 1 else 0)) := by
    apply Finset.sum_congr rfl; intro x _
    rw [hcard x, sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.mul_sum]
  rw [rhs]
  calc ∑ w ∈ G.neighborFinset v, ∑ w' ∈ G.neighborFinset v, ∑ x,
        p x * ((if G.Adj w x then (1:ℝ) else 0) * (if G.Adj w' x then 1 else 0))
      = ∑ w ∈ G.neighborFinset v, ∑ x, ∑ w' ∈ G.neighborFinset v,
        p x * ((if G.Adj w x then (1:ℝ) else 0) * (if G.Adj w' x then 1 else 0)) := by
        apply Finset.sum_congr rfl; intro w _; exact Finset.sum_comm
    _ = _ := Finset.sum_comm

end Uncovered


section Phase1
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma exists_le_of_avg {ι : Type*} [Fintype ι] [Nonempty ι] (w F : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (K : ℝ) (hK : ∑ i, w i * F i ≤ K) : ∃ i, F i ≤ K := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  refine ⟨i0, ?_⟩
  calc F i0 = ∑ i, w i * F i0 := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ i, w i * F i := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (hi0 i (Finset.mem_univ i)) (hw0 i))
    _ ≤ K := hK

/-- PHASE-1 LEMMA (finite, deterministic form of the first step of Theorem 2). Let all degrees be
≤ Δ, t ≥ 1, (t+1) Δ ≤ N = |V|, T a nonempty set of 'smooth' vertices with P2(x) ≤ M for x ∈ T, and
λ > 0. Then there are t centres c_1..c_t such that at most t M / λ^2 vertices v ∈ T have more than
Δ (1 - Δ/N)^t + λ neighbours outside N(c_1) ∪ ... ∪ N(c_t). -/
theorem phase1 (T : Finset V) (hT : T.Nonempty) (t : ℕ) (ht : 1 ≤ t) (Δ : ℝ)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) (hΔ : ((t : ℝ) + 1) * Δ ≤ Fintype.card V)
    (M lam : ℝ) (hlam : 0 < lam) (hP2 : ∀ x ∈ T, P2 G x ≤ M) :
    ∃ c : Fin t → V,
      ((T.filter (fun v => Δ * (1 - Δ / Fintype.card V) ^ t + lam < unc G c v)).card : ℝ)
        ≤ t * M / lam ^ 2 := by
  obtain ⟨p, hp, hpv⟩ := lemmaC_T G T hT t ht Δ hdeg hΔ
  have hp0 : ∀ x, 0 ≤ p x := hp.1.1
  have hp1 : ∑ x, p x = 1 := hp.1.2
  have hpT : ∀ x, x ∉ T → p x = 0 := hp.2
  have hne : Nonempty V := ⟨hT.choose⟩
  set B := Δ * (1 - Δ / Fintype.card V) ^ t with hB
  set m : V → ℝ := fun v => ∑ w ∈ G.neighborFinset v, (1 - ∑ x ∈ G.neighborFinset w, p x) ^ t
    with hm
  have hmB : ∀ v ∈ T, m v ≤ B := fun v hv => hpv v hv
  set F : (Fin t → V) → ℝ := fun c =>
    ((T.filter (fun v => B + lam < unc G c v)).card : ℝ) with hF
  have hlam2 : 0 < lam ^ 2 := by positivity
  -- pointwise Chebyshev
  have cheb : ∀ c : Fin t → V, F c ≤ ∑ v ∈ T, (unc G c v - m v) ^ 2 / lam ^ 2 := by
    intro c
    simp only [hF]
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum; intro v hv
    split_ifs with h
    · rw [Nat.cast_one, le_div_iff₀ hlam2, one_mul]
      have : lam ≤ unc G c v - m v := by linarith [hmB v hv]
      nlinarith
    · rw [Nat.cast_zero]; positivity
  -- expectation
  have hwt0 : ∀ c : Fin t → V, 0 ≤ wt p c := fun c => Finset.prod_nonneg (fun i _ => hp0 (c i))
  have hE : ∑ c : Fin t → V, wt p c * F c ≤ t * M / lam ^ 2 := by
    calc ∑ c : Fin t → V, wt p c * F c
        ≤ ∑ c : Fin t → V, wt p c * ∑ v ∈ T, (unc G c v - m v) ^ 2 / lam ^ 2 :=
          Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (cheb c) (hwt0 c))
      _ = (∑ v ∈ T, ∑ c : Fin t → V, wt p c * (unc G c v - m v) ^ 2) / lam ^ 2 := by
          rw [Finset.sum_div]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro c _
          ring
      _ ≤ (∑ v ∈ T, t * ∑ x, p x * ((G.neighborFinset x ∩ G.neighborFinset v).card : ℝ) ^ 2)
            / lam ^ 2 := by
          apply div_le_div_of_nonneg_right _ hlam2.le
          apply Finset.sum_le_sum; intro v _
          rw [← double_count G p v]
          exact var_unc G t p hp0 hp1 v
      _ ≤ (∑ v, t * ∑ x, p x * ((G.neighborFinset x ∩ G.neighborFinset v).card : ℝ) ^ 2)
            / lam ^ 2 := by
          apply div_le_div_of_nonneg_right _ hlam2.le
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
          intro v _ _
          apply mul_nonneg (Nat.cast_nonneg t)
          exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp0 x) (sq_nonneg _))
      _ = (t * ∑ x, p x * P2 G x) / lam ^ 2 := by
          congr 1
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl; intro x _
          rw [P2, Finset.mul_sum]
      _ ≤ (t * M) / lam ^ 2 := by
          apply div_le_div_of_nonneg_right _ hlam2.le
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg t)
          calc ∑ x, p x * P2 G x ≤ ∑ x, p x * M := by
                apply Finset.sum_le_sum; intro x _
                by_cases hx : x ∈ T
                · exact mul_le_mul_of_nonneg_left (hP2 x hx) (hp0 x)
                · rw [hpT x hx]; simp
            _ = M := by rw [← Finset.sum_mul, hp1, one_mul]
      _ = t * M / lam ^ 2 := rfl
  obtain ⟨c, hc⟩ := exists_le_of_avg (wt p) F hwt0 (sum_wt t p hp1) _ hE
  exact ⟨c, hc⟩

end Phase1


section Assembly
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- colouring a graph from colourings of three parts covering V -/
lemma colorable_three_parts (A B C : Finset V) (hcov : ∀ v, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (kA kB kC : ℕ) (hA : (G.induce (A : Set V)).Colorable kA)
    (hB : (G.induce (B : Set V)).Colorable kB) (hC : (G.induce (C : Set V)).Colorable kC) :
    G.Colorable (kA + kB + kC) := by
  obtain ⟨cA⟩ := hA
  obtain ⟨cB⟩ := hB
  obtain ⟨cC⟩ := hC
  let f : V → ℕ := fun v =>
    if h : v ∈ A then (cA ⟨v, h⟩ : ℕ)
    else if h' : v ∈ B then kA + (cB ⟨v, h'⟩ : ℕ)
    else if h'' : v ∈ C then kA + kB + (cC ⟨v, h''⟩ : ℕ) else 0
  have hf : ∀ v, f v < kA + kB + kC := by
    intro v
    simp only [f]
    split_ifs with h1 h2 h3
    · have := (cA ⟨v, h1⟩).isLt; omega
    · have := (cB ⟨v, h2⟩).isLt; omega
    · have := (cC ⟨v, h3⟩).isLt; omega
    · exfalso; rcases hcov v with h | h | h <;> contradiction
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨f v, hf v⟩) ?_⟩
  intro v w hvw heq
  simp only [Fin.mk.injEq] at heq
  simp only [f] at heq
  have adjA : ∀ (hv : v ∈ A) (hw : w ∈ A), (G.induce (A : Set V)).Adj ⟨v, hv⟩ ⟨w, hw⟩ :=
    fun hv hw => by simpa using hvw
  have adjB : ∀ (hv : v ∈ B) (hw : w ∈ B), (G.induce (B : Set V)).Adj ⟨v, hv⟩ ⟨w, hw⟩ :=
    fun hv hw => by simpa using hvw
  have adjC : ∀ (hv : v ∈ C) (hw : w ∈ C), (G.induce (C : Set V)).Adj ⟨v, hv⟩ ⟨w, hw⟩ :=
    fun hv hw => by simpa using hvw
  by_cases hvA : v ∈ A <;> by_cases hwA : w ∈ A
  · rw [dif_pos hvA, dif_pos hwA] at heq
    exact cA.valid (adjA hvA hwA) (Fin.ext heq)
  · rw [dif_pos hvA, dif_neg hwA] at heq
    have := (cA ⟨v, hvA⟩).isLt
    have hw' : w ∈ B ∨ w ∈ C := by rcases hcov w with h | h | h <;> first | contradiction | simp [h]
    split_ifs at heq with h1 h2 <;> first | omega | (exfalso; rcases hw' with h | h <;> contradiction)
  · rw [dif_neg hvA, dif_pos hwA] at heq
    have := (cA ⟨w, hwA⟩).isLt
    have hv' : v ∈ B ∨ v ∈ C := by rcases hcov v with h | h | h <;> first | contradiction | simp [h]
    split_ifs at heq with h1 h2 <;> first | omega | (exfalso; rcases hv' with h | h <;> contradiction)
  · rw [dif_neg hvA, dif_neg hwA] at heq
    by_cases hvB : v ∈ B <;> by_cases hwB : w ∈ B
    · rw [dif_pos hvB, dif_pos hwB] at heq
      exact cB.valid (adjB hvB hwB) (Fin.ext (by omega))
    · rw [dif_pos hvB, dif_neg hwB] at heq
      have := (cB ⟨v, hvB⟩).isLt
      have hwC : w ∈ C := by rcases hcov w with h | h | h <;> first | contradiction | exact h
      rw [dif_pos hwC] at heq
      omega
    · rw [dif_neg hvB, dif_pos hwB] at heq
      have := (cB ⟨w, hwB⟩).isLt
      have hvC : v ∈ C := by rcases hcov v with h | h | h <;> first | contradiction | exact h
      rw [dif_pos hvC] at heq
      omega
    · rw [dif_neg hvB, dif_neg hwB] at heq
      have hvC : v ∈ C := by rcases hcov v with h | h | h <;> first | contradiction | exact h
      have hwC : w ∈ C := by rcases hcov w with h | h | h <;> first | contradiction | exact h
      rw [dif_pos hvC, dif_pos hwC] at heq
      exact cC.valid (adjC hvC hwC) (Fin.ext (by omega))

lemma unc_eq_card {t : ℕ} (c : Fin t → V) (v : V) :
    unc G c v = (((G.neighborFinset v).filter (fun w => ∀ i, c i ∉ G.neighborFinset w)).card : ℝ) := by
  unfold unc indU
  rw [Finset.sum_boole]

/-- LEMMA D, finite structural form. In a triangle-free graph satisfying the hypotheses of `phase1`
the vertex set splits into U (coloured with t colours: neighbourhoods of the centres), R (inducing
max degree ≤ Δ(1-Δ/N)^t + λ) and Bad (at most |V \ T| + t M/λ² vertices); hence
χ(G) ≤ t + χ(G[R]) + χ(G[Bad]). -/
theorem lemmaD_struct (htf : G.CliqueFree 3) (T : Finset V) (hT : T.Nonempty) (t : ℕ) (ht : 1 ≤ t)
    (Δ : ℝ) (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) (hΔ : ((t : ℝ) + 1) * Δ ≤ Fintype.card V)
    (M lam : ℝ) (hlam : 0 < lam) (hP2 : ∀ x ∈ T, P2 G x ≤ M) :
    ∃ R Bad : Finset V,
      (∀ v ∈ R, (((G.neighborFinset v) ∩ R).card : ℝ) ≤ Δ * (1 - Δ / Fintype.card V) ^ t + lam) ∧
      ((Bad.card : ℝ) ≤ (Tᶜ.card : ℝ) + t * M / lam ^ 2) ∧
      ∀ kR kB : ℕ, (G.induce (R : Set V)).Colorable kR → (G.induce (Bad : Set V)).Colorable kB →
        G.Colorable (t + kR + kB) := by
  obtain ⟨c, hc⟩ := phase1 G T hT t ht Δ hdeg hΔ M lam hlam hP2
  set B := Δ * (1 - Δ / Fintype.card V) ^ t
  set U : Finset V := Finset.univ.filter (fun v => ∃ i, G.Adj (c i) v) with hU
  set R : Finset V := T.filter (fun v => v ∉ U ∧ unc G c v ≤ B + lam) with hR
  set Bad : Finset V := (Finset.univ.filter (fun v => v ∉ U ∧ v ∉ R)) with hBad
  refine ⟨R, Bad, ?_, ?_, ?_⟩
  · intro v hv
    have hv' := (Finset.mem_filter.1 hv).2
    have hsub : (G.neighborFinset v) ∩ R
        ⊆ (G.neighborFinset v).filter (fun w => ∀ i, c i ∉ G.neighborFinset w) := by
      intro w hw
      rw [Finset.mem_inter] at hw
      rw [Finset.mem_filter]
      refine ⟨hw.1, fun i hi => ?_⟩
      have hwR := (Finset.mem_filter.1 hw.2).2.1
      apply hwR
      rw [hU, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, i, ?_⟩
      rw [SimpleGraph.mem_neighborFinset] at hi
      exact hi.symm
    calc (((G.neighborFinset v) ∩ R).card : ℝ)
        ≤ (((G.neighborFinset v).filter (fun w => ∀ i, c i ∉ G.neighborFinset w)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = unc G c v := (unc_eq_card G c v).symm
      _ ≤ B + lam := hv'.2
  · have hsub : Bad ⊆ Tᶜ ∪ T.filter (fun v => B + lam < unc G c v) := by
      intro v hv
      rw [hBad, Finset.mem_filter] at hv
      rw [Finset.mem_union, Finset.mem_compl, Finset.mem_filter]
      by_cases hvT : v ∈ T
      · right
        refine ⟨hvT, ?_⟩
        by_contra hle
        push Not at hle
        exact hv.2.2 (Finset.mem_filter.2 ⟨hvT, hv.2.1, hle⟩)
      · left; exact hvT
    calc (Bad.card : ℝ) ≤ ((Tᶜ ∪ T.filter (fun v => B + lam < unc G c v)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (Tᶜ.card : ℝ) + ((T.filter (fun v => B + lam < unc G c v)).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ (Tᶜ.card : ℝ) + t * M / lam ^ 2 := by linarith [hc]
  · intro kR kB hRc hBc
    -- colour U with t colours: v gets the least i with c i ~ v
    have hUcol : (G.induce (U : Set V)).Colorable t := by
      have hex : ∀ v : (U : Set V), ∃ i, G.Adj (c i) v := by
        intro ⟨v, hv⟩
        exact (Finset.mem_filter.1 hv).2
      refine ⟨SimpleGraph.Coloring.mk (fun v => Classical.choose (hex v)) ?_⟩
      intro v w hvw heq
      have h1 := Classical.choose_spec (hex v)
      have h2 := Classical.choose_spec (hex w)
      rw [heq] at h1
      have hvw' : G.Adj v w := by simpa using hvw
      apply htf {c (Classical.choose (hex w)), (v : V), (w : V)}
      rw [SimpleGraph.is3Clique_triple_iff]
      exact ⟨h1, h2, hvw'⟩
    have hcov : ∀ v, v ∈ U ∨ v ∈ R ∨ v ∈ Bad := by
      intro v
      by_cases h1 : v ∈ U
      · left; exact h1
      · by_cases h2 : v ∈ R
        · right; left; exact h2
        · right; right; rw [hBad, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h1, h2⟩
    exact colorable_three_parts G U R Bad hcov t kR kB hUcol hRc hBc

end Assembly


universe uV
section Explicit
variable {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma sum_codeg (x : V) :
    ∑ v, (((G.neighborFinset x) ∩ G.neighborFinset v).card : ℝ)
      = ∑ w ∈ G.neighborFinset x, (G.degree w : ℝ) := by
  have h1 : ∀ v, (((G.neighborFinset x) ∩ G.neighborFinset v).card : ℝ)
      = ∑ w ∈ G.neighborFinset x, (if G.Adj v w then (1 : ℝ) else 0) := by
    intro v
    rw [Finset.sum_boole]
    congr 1
    congr 1
    ext w; simp [SimpleGraph.mem_neighborFinset]
  simp only [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 2
  ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]

/-- small codegrees give small P2: P2(x) ≤ Δ² + c·Δ² -/
lemma P2_le_of_codeg (Δ cmax : ℝ) (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) (hc0 : 0 ≤ cmax)
    (hcod : ∀ u v, u ≠ v → (((G.neighborFinset u) ∩ G.neighborFinset v).card : ℝ) ≤ cmax)
    (x : V) : P2 G x ≤ Δ ^ 2 + cmax * Δ ^ 2 := by
  have hΔ0 : 0 ≤ Δ := le_trans (Nat.cast_nonneg _) (hdeg x)
  unfold P2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hself : (((G.neighborFinset x) ∩ G.neighborFinset x).card : ℝ) ^ 2 ≤ Δ ^ 2 := by
    rw [Finset.inter_self, SimpleGraph.card_neighborFinset_eq_degree]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hdeg x) 2
  have hrest : ∑ v ∈ Finset.univ.erase x, (((G.neighborFinset x) ∩ G.neighborFinset v).card : ℝ) ^ 2
      ≤ cmax * Δ ^ 2 := by
    calc ∑ v ∈ Finset.univ.erase x, (((G.neighborFinset x) ∩ G.neighborFinset v).card : ℝ) ^ 2
        ≤ ∑ v ∈ Finset.univ.erase x, cmax * (((G.neighborFinset x) ∩ G.neighborFinset v).card : ℝ) := by
          apply Finset.sum_le_sum; intro v hv
          have hne : x ≠ v := fun h => (Finset.mem_erase.1 hv).1 h.symm
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hcod x v hne) (Nat.cast_nonneg _)
      _ ≤ cmax * ∑ v, (((G.neighborFinset x) ∩ G.neighborFinset v).card : ℝ) := by
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ hc0
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)
      _ = cmax * ∑ w ∈ G.neighborFinset x, (G.degree w : ℝ) := by rw [sum_codeg]
      _ ≤ cmax * ∑ w ∈ G.neighborFinset x, Δ := by
          apply mul_le_mul_of_nonneg_left _ hc0
          exact Finset.sum_le_sum (fun w _ => hdeg w)
      _ = cmax * ((G.degree x : ℝ) * Δ) := by
          rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ cmax * Δ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hc0
          rw [sq]; exact mul_le_mul_of_nonneg_right (hdeg x) hΔ0
  linarith

/-- LEMMA D, explicit form with black-box colouring bounds. Suppose every triangle-free graph of
max degree ≤ D is KM D-colourable (Molloy) and every triangle-free graph on ≤ m vertices is
KD m-colourable (Davies-Illingworth), with KD monotone. Let G be triangle-free, degrees ≤ Δ, all
codegrees of distinct pairs ≤ c, t ≥ 1, (t+1)Δ ≤ N = |V|, λ > 0. Then
  χ(G) ≤ t + KM ⌊Δ(1-Δ/N)^t + λ⌋ + KD ⌊t (Δ² + cΔ²)/λ²⌋. -/
theorem lemmaD_explicit [Nonempty V] (htf : G.CliqueFree 3) (t : ℕ) (ht : 1 ≤ t) (Δ cmax lam : ℝ)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) (hΔ : ((t : ℝ) + 1) * Δ ≤ Fintype.card V)
    (hc0 : 0 ≤ cmax)
    (hcod : ∀ u v, u ≠ v → (((G.neighborFinset u) ∩ G.neighborFinset v).card : ℝ) ≤ cmax)
    (hlam : 0 < lam)
    (KM KD : ℕ → ℕ)
    (hKM : ∀ (D : ℕ) {W : Type uV} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.CliqueFree 3 → (∀ w, (Finset.univ.filter (H.Adj w)).card ≤ D) →
        H.Colorable (KM D))
    (hKD : ∀ (m : ℕ) {W : Type uV} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.CliqueFree 3 → Fintype.card W ≤ m → H.Colorable (KD m)) :
    G.Colorable (t + KM ⌊Δ * (1 - Δ / Fintype.card V) ^ t + lam⌋₊
      + KD ⌊t * (Δ ^ 2 + cmax * Δ ^ 2) / lam ^ 2⌋₊) := by
  have hT : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  obtain ⟨R, Bad, hRdeg, hBad, hcol⟩ := lemmaD_struct G htf Finset.univ hT t ht Δ hdeg hΔ
    (Δ ^ 2 + cmax * Δ ^ 2) lam hlam (fun x _ => P2_le_of_codeg G Δ cmax hdeg hc0 hcod x)
  apply hcol
  · -- residual part: Molloy black box
    apply hKM
    · exact htf.comap ⟨SimpleGraph.Copy.induce G (R : Set V)⟩
    · intro w
      have hw := hRdeg w.1 w.2
      have hsub : ((Finset.univ.filter ((G.induce (R : Set V)).Adj w)).card : ℝ)
          ≤ (((G.neighborFinset w.1) ∩ R).card : ℝ) := by
        have : (Finset.univ.filter ((G.induce (R : Set V)).Adj w)).card
            = ((G.neighborFinset w.1) ∩ R).card := by
          apply Finset.card_bij (fun u _ => u.1)
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              SimpleGraph.induce_adj] at hu
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
            exact ⟨hu, u.2⟩
          · intro u _ u' _ h; exact Subtype.ext h
          · intro y hy
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
            refine ⟨⟨y, hy.2⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              SimpleGraph.induce_adj]
            exact hy.1
        exact_mod_cast this.le
      have h2 : ((Finset.univ.filter ((G.induce (R : Set V)).Adj w)).card : ℝ)
          ≤ Δ * (1 - Δ / Fintype.card V) ^ t + lam := le_trans hsub hw
      exact Nat.le_floor h2
  · -- bad part: DI black box
    apply hKD
    · exact htf.comap ⟨SimpleGraph.Copy.induce G (Bad : Set V)⟩
    · have hc : Fintype.card ((Bad : Set V)) = Bad.card := by
        simp only [Finset.coe_sort_coe, Fintype.card_coe]
      rw [hc]
      apply Nat.le_floor
      have : ((Finset.univ : Finset V)ᶜ.card : ℝ) = 0 := by simp
      linarith

end Explicit

end OMA.Erdos1013Opus


namespace OMA.Erdos1013Opus
open Filter

lemma div_log_mono {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hlx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hly : 1 ≤ Real.log y := le_trans hlx (Real.log_le_log hx0 hxy)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  -- x log y ≤ y log x
  have h1 : Real.log y - Real.log x ≤ y / x - 1 := by
    rw [← Real.log_div hy0.ne' hx0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  have h2 : x * (Real.log y - Real.log x) ≤ y - x := by
    calc x * (Real.log y - Real.log x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h1 hx0.le
      _ = y - x := by field_simp
  have h3 : y - x ≤ (y - x) * Real.log x := by
    have : 0 ≤ y - x := by linarith
    nlinarith
  nlinarith

lemma one_sub_pow_le_exp (t : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ t ≤ Real.exp (-(t * x)) := by
  have h : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x); linarith
  calc (1 - x) ^ t ≤ (Real.exp (-x)) ^ t := pow_le_pow_left₀ (by linarith) h t
    _ = Real.exp (-(t * x)) := by rw [← Real.exp_nat_mul]; ring_nf

lemma dq_eq {N : ℝ} (hN : 1 < N) :
    Real.sqrt (N * Real.log N) * Real.sqrt (N / Real.log N) = N := by
  have hl : 0 < Real.log N := Real.log_pos hN
  rw [← Real.sqrt_mul (by positivity)]
  have : N * Real.log N * (N / Real.log N) = N ^ 2 := by field_simp
  rw [this, Real.sqrt_sq (by linarith)]

lemma d_div_log {N : ℝ} (hN : 1 < N) :
    Real.sqrt (N * Real.log N) / Real.log N = Real.sqrt (N / Real.log N) := by
  have hl : 0 < Real.log N := Real.log_pos hN
  rw [div_eq_iff hl.ne']
  have : N * Real.log N = (N / Real.log N) * (Real.log N) ^ 2 := by field_simp
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hl.le]

lemma tendsto_xlog : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  have h' : Tendsto (fun x => Real.log x / x) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨h, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos (Real.log_pos hx) (by linarith)
  have := h'.inv_tendsto_nhdsGT_zero
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  simp [inv_div]

lemma tendsto_q : Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) / Real.log N)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_xlog.comp tendsto_natCast_atTop_atTop)

lemma tendsto_d : Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) * Real.log N)) atTop atTop := by
  have h : Tendsto (fun x : ℝ => x * Real.log x) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
  exact Real.tendsto_sqrt_atTop.comp (h.comp tendsto_natCast_atTop_atTop)


lemma a_facts : let a := Real.sqrt (Real.exp 1 / 2)
    0 < a ∧ a ^ 2 = Real.exp 1 / 2 ∧ 1 / a = 2 * a / Real.exp 1 ∧ a / Real.exp 1 ≤ 1 / 2 ∧
      2 * Real.sqrt (2 / Real.exp 1) = 2 / a := by
  intro a
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = Real.exp 1 / 2 := Real.sq_sqrt (by positivity)
  refine ⟨ha, ha2, ?_, ?_, ?_⟩
  · field_simp; nlinarith
  · rw [div_le_iff₀ he]
    nlinarith
  · have : Real.sqrt (2 / Real.exp 1) = 1 / a := by
      rw [show (2 : ℝ) / Real.exp 1 = 1 / (Real.exp 1 / 2) by field_simp]
      rw [Real.sqrt_div' 1 (by positivity : (0:ℝ) ≤ Real.exp 1 / 2), Real.sqrt_one]
    rw [this]; ring

end OMA.Erdos1013Opus

namespace OMA.Erdos1013Opus
open Filter

set_option maxHeartbeats 1000000 in
/-- MAIN ASSEMBLY (terminal step of Theorem 2), with Molloy's and Davies-Illingworth's bounds as
hypotheses in the exact form proved in the clone. -/
theorem smooth_assembly (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (Δ₀ N₀ : ℕ) (hΔ₀ : 3 ≤ Δ₀)
    (hKM : ∀ (D : ℕ) {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.CliqueFree 3 → (∀ w, (Finset.univ.filter (H.Adj w)).card ≤ D) →
        H.Colorable (Nat.ceil ((1 + γ / 8) * ((max D Δ₀ : ℕ) : ℝ) / Real.log ((max D Δ₀ : ℕ) : ℝ))))
    (hKD : ∀ (m : ℕ) {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.CliqueFree 3 → Fintype.card W ≤ m →
        H.Colorable ⌊(2 + 4 * (γ / 8)) * (if m < 16 then 0 else Real.sqrt ((m : ℝ) / Real.log m))
          + N₀⌋₊) :
    ∃ ε > 0, ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      (∀ v, (G.degree v : ℝ) ≤ Real.sqrt (Real.exp 1 / 2) * Real.sqrt (N * Real.log N)) →
      (∀ u v, u ≠ v → (((G.neighborFinset u) ∩ G.neighborFinset v).card : ℝ)
          ≤ ε * Real.sqrt (N * Real.log N)) →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ) * Real.sqrt (N / Real.log N) := by
  obtain ⟨ha, ha2, hainv, hae, hkappa⟩ := a_facts
  set a := Real.sqrt (Real.exp 1 / 2) with ha_def
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  set δ := γ / 8 with hδ
  set γ' := γ / 32 with hγ'
  set c := γ ^ 2 / 256 with hc
  set ε := c * γ' ^ 2 / (2 * a) with hε
  have hγ'0 : 0 < γ' := by positivity
  have hc0 : 0 < c := by positivity
  have hε0 : 0 < ε := by positivity
  refine ⟨ε, hε0, ?_⟩
  -- eventual conditions
  have hq := tendsto_q
  have hd := tendsto_d
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlog1p : 0 < Real.log (1 + γ') := Real.log_pos (by linarith)
  have hev : ∀ᶠ N : ℕ in atTop,
      2 * a ≤ Real.sqrt ((N : ℝ) / Real.log N) ∧
      2 * a / Real.log (1 + γ') ≤ Real.sqrt ((N : ℝ) / Real.log N) ∧
      (Δ₀ : ℝ) ≤ (a / Real.exp 1) * Real.sqrt ((N : ℝ) * Real.log N) ∧
      -2 * Real.log (a / Real.exp 1) ≤ Real.log (Real.log (N : ℝ)) ∧
      1 / ε ≤ Real.sqrt ((N : ℝ) * Real.log N) ∧
      16 / c ≤ (N : ℝ) ∧
      -2 * Real.log c ≤ Real.log (N : ℝ) ∧
      ((N₀ : ℝ) + 2) / (γ / 8) ≤ Real.sqrt ((N : ℝ) / Real.log N) ∧
      (3 : ℝ) ≤ (N : ℝ) := by
    have hae0 : 0 < a / Real.exp 1 := div_pos ha he
    refine (hq.eventually_ge_atTop (2 * a)).and ((hq.eventually_ge_atTop _).and
      (((hd.eventually_ge_atTop ((Δ₀ : ℝ) / (a / Real.exp 1)))).mono (fun N hN => ?_) |>.and
      ((hloglog.eventually_ge_atTop _).and ((hd.eventually_ge_atTop _).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((hlog.eventually_ge_atTop _).and
      ((hq.eventually_ge_atTop _).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop _))))))))
    rw [div_le_iff₀ hae0] at hN
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hev
  refine ⟨N₁, fun N hN G _ htf hdeg hcod => ?_⟩
  obtain ⟨E1, E2, E3, E4, E5, E6, E7, E8, E9⟩ := hN₁ N hN
  set d := Real.sqrt ((N : ℝ) * Real.log N) with hd_def
  set q := Real.sqrt ((N : ℝ) / Real.log N) with hq_def
  have hN1 : (1 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hdq : d * q = N := dq_eq hN1
  have hdlog : d / Real.log N = q := d_div_log hN1
  have hd0 : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  -- the number of centres
  have hqa2 : (2 : ℝ) ≤ q / a := by rw [le_div_iff₀ ha]; linarith
  have hfl : 2 ≤ ⌊q / a⌋₊ := Nat.le_floor (by exact_mod_cast hqa2)
  set t := ⌊q / a⌋₊ - 1 with ht_def
  have ht1 : 1 ≤ t := by omega
  have htq : (t : ℝ) + 1 ≤ q / a := by
    have h1 : t + 1 = ⌊q / a⌋₊ := by omega
    have h2 : ((⌊q / a⌋₊ : ℕ) : ℝ) ≤ q / a := Nat.floor_le (by positivity)
    rw [← h1] at h2; push_cast at h2; exact h2
  have htlow : q / a - 2 ≤ (t : ℝ) := by
    have h1 : q / a < (⌊q / a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (t : ℝ) = (⌊q / a⌋₊ : ℝ) - 1 := by
      rw [ht_def, Nat.cast_sub (by omega)]; simp
    rw [h2]; linarith
  -- degree bound and the condition (t+1) Δ ≤ N
  set Δ := a * d with hΔ_def
  have hΔ0 : 0 < Δ := mul_pos ha hd0
  have hcardN : (Fintype.card (Fin N) : ℝ) = N := by simp
  have hΔN : ((t : ℝ) + 1) * Δ ≤ Fintype.card (Fin N) := by
    rw [hcardN]
    calc ((t : ℝ) + 1) * Δ ≤ (q / a) * Δ := mul_le_mul_of_nonneg_right htq hΔ0.le
      _ = d * q := by rw [hΔ_def]; field_simp
      _ = N := hdq
  have hne : Nonempty (Fin N) := ⟨⟨0, by
    have : (3 : ℝ) ≤ N := E9
    have : 3 ≤ N := by exact_mod_cast this
    omega⟩⟩
  have hlam0 : 0 < γ' * d := mul_pos hγ'0 hd0
  have hcol := lemmaD_explicit G htf t ht1 Δ (ε * d) (γ' * d) hdeg hΔN
    (by positivity) hcod hlam0 _ _ hKM hKD
  refine ⟨_, hcol, ?_⟩
  clear hcol
  -- bound for the residual (Molloy) term
  have hΔN' : Δ / (Fintype.card (Fin N) : ℝ) = a / q := by
    rw [hcardN, hΔ_def, ← hdq]; field_simp
  have haq0 : 0 ≤ a / q := by positivity
  have haq1 : a / q ≤ 1 := by rw [div_le_one hq0]; linarith
  obtain ⟨B, hB_def⟩ : ∃ B, B = Δ * (1 - Δ / (Fintype.card (Fin N) : ℝ)) ^ t := ⟨_, rfl⟩
  rw [← hB_def]
  have hexp : Real.exp (2 * a / q) ≤ 1 + γ' := by
    have h1 : 2 * a / q ≤ Real.log (1 + γ') := by
      rw [div_le_iff₀ hq0]
      rw [div_le_iff₀ hlog1p] at E2
      linarith
    calc Real.exp (2 * a / q) ≤ Real.exp (Real.log (1 + γ')) := Real.exp_le_exp.2 h1
      _ = 1 + γ' := Real.exp_log (by linarith)
  have hB : B ≤ (a / Real.exp 1) * d * (1 + γ') := by
    rw [hB_def, hΔN']
    have h1 := one_sub_pow_le_exp t haq0 haq1
    have h2 : -((t : ℝ) * (a / q)) ≤ -1 + 2 * a / q := by
      have : (q / a - 2) * (a / q) ≤ (t : ℝ) * (a / q) := mul_le_mul_of_nonneg_right htlow haq0
      have e1 : (q / a - 2) * (a / q) = 1 - 2 * a / q := by field_simp
      linarith
    have h3 : Real.exp (-((t : ℝ) * (a / q))) ≤ Real.exp (-1) * (1 + γ') := by
      calc Real.exp (-((t : ℝ) * (a / q))) ≤ Real.exp (-1 + 2 * a / q) := Real.exp_le_exp.2 h2
        _ = Real.exp (-1) * Real.exp (2 * a / q) := by rw [Real.exp_add]
        _ ≤ Real.exp (-1) * (1 + γ') := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    have h4 : (1 - a / q) ^ t ≤ Real.exp (-1) * (1 + γ') := le_trans h1 h3
    have h5 : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg]; ring
    calc Δ * (1 - a / q) ^ t ≤ Δ * (Real.exp (-1) * (1 + γ')) :=
          mul_le_mul_of_nonneg_left h4 hΔ0.le
      _ = (a / Real.exp 1) * d * (1 + γ') := by rw [h5, hΔ_def]; ring
  obtain ⟨D1, hD1_def⟩ : ∃ D1, D1 = (a / Real.exp 1 + 2 * γ') * d := ⟨_, rfl⟩
  have hae1 : a / Real.exp 1 ≤ 1 := by linarith
  have hBl : B + γ' * d ≤ D1 := by
    have e1 : (a / Real.exp 1) * d * (1 + γ') = (a / Real.exp 1) * d + (a / Real.exp 1) * (γ' * d) := by
      ring
    have e2 : (a / Real.exp 1) * (γ' * d) ≤ γ' * d := by
      have := mul_le_mul_of_nonneg_right hae1 hlam0.le; linarith
    have e3 : D1 = (a / Real.exp 1) * d + 2 * (γ' * d) := by rw [hD1_def]; ring
    linarith
  obtain ⟨D', hD'_def⟩ : ∃ D', D' = max ⌊B + γ' * d⌋₊ Δ₀ := ⟨_, rfl⟩
  rw [← hD'_def]
  have hD'le : (D' : ℝ) ≤ D1 := by
    rw [hD'_def, Nat.cast_max]
    apply max_le
    · have hB0 : 0 ≤ B := by
        rw [hB_def, hΔN']; exact mul_nonneg hΔ0.le (pow_nonneg (by linarith) t)
      exact le_trans (Nat.floor_le (by linarith)) hBl
    · have : (a / Real.exp 1) * d ≤ D1 := by
        have e : D1 = (a / Real.exp 1) * d + 2 * γ' * d := by rw [hD1_def]; ring
        have : 0 ≤ 2 * γ' * d := by positivity
        linarith
      linarith
  have hD'ge : Real.exp 1 ≤ (D' : ℝ) := by
    have : (Δ₀ : ℝ) ≤ D' := by rw [hD'_def]; exact_mod_cast le_max_right _ _
    have h3 : (3 : ℝ) ≤ Δ₀ := by exact_mod_cast hΔ₀
    linarith
  have hlogd : Real.log d = (Real.log N + Real.log (Real.log N)) / 2 := by
    rw [hd_def, Real.log_sqrt (by positivity), Real.log_mul (by positivity) hlogN.ne']
  have hlogD1 : Real.log N / 2 ≤ Real.log D1 := by
    have hae0 : 0 < a / Real.exp 1 := div_pos ha he
    have h1 : (a / Real.exp 1) * d ≤ D1 := by
      have e : D1 = (a / Real.exp 1) * d + 2 * γ' * d := by rw [hD1_def]; ring
      have : 0 ≤ 2 * γ' * d := by positivity
      linarith
    have h2 : Real.log ((a / Real.exp 1) * d) ≤ Real.log D1 :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul hae0.ne' hd0.ne', hlogd] at h2
    linarith
  have hKMbound : ((Nat.ceil ((1 + γ / 8) * (D' : ℝ) / Real.log (D' : ℝ)) : ℕ) : ℝ)
      ≤ (1 + γ / 8) * (2 * (a / Real.exp 1 + 2 * γ') * q) + 1 := by
    have hlogD' : 0 < Real.log (D' : ℝ) := by
      have : (1 : ℝ) < D' := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact Real.log_pos this
    have h1 : (D' : ℝ) / Real.log D' ≤ D1 / Real.log D1 := div_log_mono hD'ge hD'le
    have hD1pos : 0 < D1 := by linarith
    have h2 : D1 / Real.log D1 ≤ 2 * (a / Real.exp 1 + 2 * γ') * q := by
      have hlD1 : 0 < Real.log D1 := by linarith
      rw [div_le_iff₀ hlD1]
      have e1 : D1 = (a / Real.exp 1 + 2 * γ') * (q * Real.log N) := by
        rw [hD1_def, ← hdlog]; field_simp
      have hk : 0 ≤ a / Real.exp 1 + 2 * γ' := by positivity
      have e2 : q * Real.log N ≤ 2 * q * Real.log D1 := by
        have := mul_le_mul_of_nonneg_left hlogD1 hq0.le
        linarith
      calc D1 = (a / Real.exp 1 + 2 * γ') * (q * Real.log N) := e1
        _ ≤ (a / Real.exp 1 + 2 * γ') * (2 * q * Real.log D1) := mul_le_mul_of_nonneg_left e2 hk
        _ = 2 * (a / Real.exp 1 + 2 * γ') * q * Real.log D1 := by ring
    have h12 : (D' : ℝ) / Real.log D' ≤ 2 * (a / Real.exp 1 + 2 * γ') * q := le_trans h1 h2
    have hg8 : (0 : ℝ) ≤ 1 + γ / 8 := by linarith
    have h3 : (1 + γ / 8) * (D' : ℝ) / Real.log (D' : ℝ)
        ≤ (1 + γ / 8) * (2 * (a / Real.exp 1 + 2 * γ') * q) := by
      have e : (1 + γ / 8) * (D' : ℝ) / Real.log (D' : ℝ) = (1 + γ / 8) * ((D' : ℝ) / Real.log D') := by
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h12 hg8
    have h0 : (0 : ℝ) ≤ (1 + γ / 8) * (D' : ℝ) / Real.log (D' : ℝ) := by
      apply div_nonneg (mul_nonneg hg8 (Nat.cast_nonneg _)) hlogD'.le
    have h4 := Nat.ceil_lt_add_one h0
    linarith
  -- bound for the bad-part (Davies-Illingworth) term
  obtain ⟨M', hM'⟩ : ∃ M', M' = (t : ℝ) * (Δ ^ 2 + ε * d * Δ ^ 2) / (γ' * d) ^ 2 := ⟨_, rfl⟩
  rw [← hM']
  have hεd : 1 ≤ ε * d := by rw [div_le_iff₀ hε0] at E5; linarith
  have hM'le : M' ≤ c * N := by
    have e1 : M' = (t : ℝ) * a ^ 2 * (1 + ε * d) / γ' ^ 2 := by
      rw [hM', hΔ_def]; field_simp
    have hc_eq : c = 2 * a * ε / γ' ^ 2 := by rw [hε]; field_simp
    rw [e1, hc_eq, ← hdq]
    have ht' : (t : ℝ) ≤ q / a := by linarith
    have h1 : (1 + ε * d) ≤ 2 * (ε * d) := by linarith
    rw [div_le_iff₀ (by positivity)]
    have h2 : (t : ℝ) * a ^ 2 * (1 + ε * d) ≤ (q / a) * a ^ 2 * (2 * (ε * d)) := by
      have ha2' : 0 ≤ a ^ 2 := by positivity
      have hx : 0 ≤ (1 + ε * d) := by linarith
      calc (t : ℝ) * a ^ 2 * (1 + ε * d) ≤ (q / a) * a ^ 2 * (1 + ε * d) := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' ha2') hx
        _ ≤ (q / a) * a ^ 2 * (2 * (ε * d)) := by
            apply mul_le_mul_of_nonneg_left h1 (by positivity)
    have e2 : (q / a) * a ^ 2 * (2 * (ε * d)) = 2 * a * ε / γ' ^ 2 * (d * q) * γ' ^ 2 := by
      field_simp
    linarith
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊M'⌋₊ := ⟨_, rfl⟩
  rw [← hm]
  have hM'0 : 0 ≤ M' := by rw [hM']; positivity
  have hmle : (m : ℝ) ≤ c * N := by rw [hm]; exact le_trans (Nat.floor_le hM'0) hM'le
  have hcN : 16 ≤ c * N := by rw [div_le_iff₀ hc0] at E6; linarith
  have hDF : (if m < 16 then (0 : ℝ) else Real.sqrt ((m : ℝ) / Real.log m)) ≤ (γ / 11) * q := by
    split_ifs with hm16
    · positivity
    · have hm16' : (16 : ℝ) ≤ m := by
        have h := not_lt.mp hm16
        have h2 : ((16 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h
        simpa using h2
      have he16 : Real.exp 1 ≤ (m : ℝ) := by linarith
      have h1 : (m : ℝ) / Real.log m ≤ (c * N) / Real.log (c * N) := div_log_mono he16 hmle
      have hlogcN : Real.log N / 2 ≤ Real.log (c * N) := by
        rw [Real.log_mul hc0.ne' (by positivity)]; linarith
      have hlogcN0 : 0 < Real.log (c * N) := by linarith
      have h2 : (c * N) / Real.log (c * N) ≤ (2 * c) * ((N : ℝ) / Real.log N) := by
        rw [div_le_iff₀ hlogcN0]
        have : (2 * c) * ((N : ℝ) / Real.log N) * Real.log (c * N)
            ≥ (2 * c) * ((N : ℝ) / Real.log N) * (Real.log N / 2) := by
          apply mul_le_mul_of_nonneg_left hlogcN (by positivity)
        have e : (2 * c) * ((N : ℝ) / Real.log N) * (Real.log N / 2) = c * N := by
          field_simp
        linarith
      have h3 : Real.sqrt ((m : ℝ) / Real.log m) ≤ Real.sqrt ((2 * c) * ((N : ℝ) / Real.log N)) :=
        Real.sqrt_le_sqrt (le_trans h1 h2)
      have h4 : Real.sqrt ((2 * c) * ((N : ℝ) / Real.log N)) = Real.sqrt (2 * c) * q := by
        rw [Real.sqrt_mul (by positivity)]
      have h5 : Real.sqrt (2 * c) ≤ γ / 11 := by
        rw [show γ / 11 = Real.sqrt ((γ / 11) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
        apply Real.sqrt_le_sqrt
        rw [hc]; nlinarith
      calc Real.sqrt ((m : ℝ) / Real.log m) ≤ Real.sqrt (2 * c) * q := by rw [← h4]; exact h3
        _ ≤ (γ / 11) * q := mul_le_mul_of_nonneg_right h5 hq0.le
  have hKDbound : ((⌊(2 + 4 * δ) * (if m < 16 then (0 : ℝ) else Real.sqrt ((m : ℝ) / Real.log m))
      + N₀⌋₊ : ℕ) : ℝ) ≤ (2 + 4 * δ) * ((γ / 11) * q) + N₀ := by
    have h0 : 0 ≤ (2 + 4 * δ) * (if m < 16 then (0 : ℝ) else Real.sqrt ((m : ℝ) / Real.log m))
        + N₀ := by
      apply add_nonneg _ (Nat.cast_nonneg _)
      apply mul_nonneg (by positivity)
      split_ifs <;> positivity
    have h1 := Nat.floor_le h0
    have h2 : (2 + 4 * δ) * (if m < 16 then (0 : ℝ) else Real.sqrt ((m : ℝ) / Real.log m))
        ≤ (2 + 4 * δ) * ((γ / 11) * q) := mul_le_mul_of_nonneg_left hDF (by positivity)
    linarith
  -- final count
  push_cast
  have hKM' : ((Nat.ceil ((1 + δ) * (D' : ℝ) / Real.log (D' : ℝ)) : ℕ) : ℝ)
      ≤ (1 + δ) * (2 * (a / Real.exp 1 + 2 * γ') * q) + 1 := hKMbound
  have hkap : 2 * Real.sqrt (2 / Real.exp 1) = 1 / a + 2 * (a / Real.exp 1) := by
    rw [hkappa, show (2 : ℝ) / a = 1 / a + 1 / a by ring, hainv]; ring
  have ht' : (t : ℝ) ≤ q / a - 1 := by linarith
  have hr : a / Real.exp 1 ≤ 1 / 2 := hae
  have hδ8 : δ = γ / 8 := hδ
  have hγ32 : γ' = γ / 32 := hγ'
  have hN0 : (N₀ : ℝ) ≤ (γ / 8) * q - 2 := by
    rw [div_le_iff₀ (by positivity)] at E8; linarith
  have hδq : 0 ≤ δ * q := by positivity
  have f1 : 2 * δ * (a / Real.exp 1) * q ≤ δ * q := by
    have h := mul_le_mul_of_nonneg_left (show 2 * (a / Real.exp 1) ≤ 1 by linarith) hδq
    calc 2 * δ * (a / Real.exp 1) * q = δ * q * (2 * (a / Real.exp 1)) := by ring
      _ ≤ δ * q * 1 := h
      _ = δ * q := by ring
  have f2 : 4 * γ' * (1 + δ) * q ≤ (9 / 64) * γ * q := by
    have hg : 0 ≤ (γ / 8) * q := by positivity
    have h1 : 1 + δ ≤ 9 / 8 := by rw [hδ8]; linarith
    calc 4 * γ' * (1 + δ) * q = ((γ / 8) * q) * (1 + δ) := by rw [hγ32]; ring
      _ ≤ ((γ / 8) * q) * (9 / 8) := mul_le_mul_of_nonneg_left h1 hg
      _ = (9 / 64) * γ * q := by ring
  have f3 : (2 + 4 * δ) * ((γ / 11) * q) ≤ (5 / 22) * γ * q := by
    have hg : 0 ≤ (γ / 11) * q := by positivity
    have h1 : 2 + 4 * δ ≤ 5 / 2 := by rw [hδ8]; linarith
    calc (2 + 4 * δ) * ((γ / 11) * q) ≤ (5 / 2) * ((γ / 11) * q) := mul_le_mul_of_nonneg_right h1 hg
      _ = (5 / 22) * γ * q := by ring
  have hqa : q / a = (1 / a) * q := by ring
  have e1 : (1 + δ) * (2 * (a / Real.exp 1 + 2 * γ') * q)
      = 2 * (a / Real.exp 1) * q + 2 * δ * (a / Real.exp 1) * q + 4 * γ' * (1 + δ) * q := by ring
  have hdq' : δ * q = (γ / 8) * q := by rw [hδ8]
  have hγq : 0 ≤ γ * q := by positivity
  rw [hkap]
  have efin : (1 / a + 2 * (a / Real.exp 1) + γ) * q
      = (1 / a) * q + 2 * (a / Real.exp 1) * q + γ * q := by ring
  rw [efin]
  linarith [ht', hKM', e1, f1, f2, hKDbound, f3, hN0, hqa, hdq', hγq]

end OMA.Erdos1013Opus

namespace Erdos1104Upper
open OMA.Erdos1013Opus

/-- Davies-Illingworth as a black box for arbitrary finite vertex types. -/
lemma di_blackbox (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ (m : ℕ) {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.CliqueFree 3 → Fintype.card W ≤ m →
        H.Colorable ⌊(2 + 4 * δ) * (if m < 16 then 0 else diFun (m : ℝ)) + N₀⌋₊ := by
  obtain ⟨N₀, -, hN₀⟩ := di_induction δ hδ0 hδ1
  refine ⟨N₀, fun m W _ _ H _ htf hcard => ?_⟩
  set n := Fintype.card W
  let e : W ≃ Fin n := Fintype.equivFin W
  let G' : SimpleGraph (Fin n) := H.comap e.symm
  have iso : H ≃g G' := { toEquiv := e, map_rel_iff' := by intro a b; simp [G'] }
  have htf' : G'.CliqueFree 3 := htf.comap ⟨iso.symm.toEmbedding.toCopy⟩
  obtain ⟨k, hk, hkle⟩ := hN₀ n G' htf'
  have hH : H.Colorable k := hk.of_hom iso.toHom
  apply hH.mono
  apply Nat.le_floor
  have hmono : (if n < 16 then (0 : ℝ) else diFun (n : ℝ)) ≤ (if m < 16 then 0 else diFun (m : ℝ)) := by
    by_cases hn : n < 16
    · rw [if_pos hn]
      split_ifs
      · exact le_refl _
      · exact Real.sqrt_nonneg _
    · have hm : ¬ m < 16 := by omega
      rw [if_neg hn, if_neg hm]
      apply diFun_monotoneOn
      · simp only [Set.mem_Ici]; exact_mod_cast (not_lt.mp hn)
      · simp only [Set.mem_Ici]; exact_mod_cast (not_lt.mp hm)
      · exact_mod_cast hcard
  have h4 : 0 ≤ 2 + 4 * δ := by linarith
  calc (k : ℝ) ≤ (2 + 4 * δ) * (if n < 16 then 0 else diFun (n : ℝ)) + N₀ := hkle
    _ ≤ (2 + 4 * δ) * (if m < 16 then 0 else diFun (m : ℝ)) + N₀ := by
      have := mul_le_mul_of_nonneg_left hmono h4
      linarith

/-- Molloy as a black box with a monotone colour count (any threshold Δ₁ ≥ Δ₀). -/
lemma molloy_blackbox (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Δ₀ : ℕ, ∀ Δ₁ ≥ Δ₀, ∀ (D : ℕ) {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.CliqueFree 3 → (∀ w, (Finset.univ.filter (H.Adj w)).card ≤ D) →
        H.Colorable (Nat.ceil ((1 + δ) * ((max D Δ₁ : ℕ) : ℝ) / Real.log ((max D Δ₁ : ℕ) : ℝ))) := by
  obtain ⟨Δ₀, hΔ₀⟩ := molloy_triangle_free δ hδ0 hδ1
  refine ⟨Δ₀, fun Δ₁ hΔ₁ D W _ _ H _ htf hdeg => ?_⟩
  exact hΔ₀ (max D Δ₁) (le_trans hΔ₁ (le_max_right _ _)) H htf
    (fun w => le_trans (hdeg w) (le_max_left _ _))

end Erdos1104Upper

namespace Erdos1104Upper
open OMA.Erdos1013Opus

/-- THEOREM 2 (terminal form), fully formal: for every γ ∈ (0,1] there is ε > 0 such that for all
large N, every triangle-free graph on N vertices with maximum degree ≤ √(e/2)·√(N log N) and all
codegrees ≤ ε √(N log N) has chromatic number ≤ (2√(2/e) + γ) √(N / log N). -/
theorem smooth_chi_bound (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ ε > 0, ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      (∀ v, (G.degree v : ℝ) ≤ Real.sqrt (Real.exp 1 / 2) * Real.sqrt (N * Real.log N)) →
      (∀ u v, u ≠ v → (((G.neighborFinset u) ∩ G.neighborFinset v).card : ℝ)
          ≤ ε * Real.sqrt (N * Real.log N)) →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ) * Real.sqrt (N / Real.log N) := by
  obtain ⟨Δ₀, hM⟩ := molloy_blackbox (γ / 8) (by positivity) (by linarith)
  obtain ⟨N₀, hD⟩ := di_blackbox (γ / 8) (by positivity) (by linarith)
  exact smooth_assembly γ hγ hγ1 (max Δ₀ 3) N₀ (le_max_right _ _)
    (fun D W _ _ H _ htf hdeg => hM (max Δ₀ 3) (le_max_left _ _) D H htf hdeg)
    (fun m W _ _ H _ htf hcard => by
      have := hD m H htf hcard
      simpa [diFun] using this)

end Erdos1104Upper

namespace OMA.Erdos1013Opus

/-- Removing the closed... (the neighbourhood of v) keeps triangle-freeness, does not increase codegrees,
and costs one colour. -/
lemma remove_nbhd_codeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (v : Fin n) (C : ℝ)
    (hcod : ∀ u w, u ≠ w → (((G.neighborFinset u) ∩ G.neighborFinset w).card : ℝ) ≤ C) :
    let m := (Finset.univ.filter (G.Adj v)).card
    ∃ (G' : SimpleGraph (Fin (n - m))) (_ : DecidableRel G'.Adj), G'.CliqueFree 3 ∧
      (∀ i j, i ≠ j → (((G'.neighborFinset i) ∩ G'.neighborFinset j).card : ℝ) ≤ C) ∧
      ∀ k' : ℕ, G'.Colorable k' → G.Colorable (k' + 1) := by
  intro m
  let R := Finset.univ.filter (fun w : Fin n => ¬ G.Adj v w)
  have hmR : m + R.card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun w => G.Adj v w)
    simpa [m, R] using h
  have hcard_sub : Fintype.card {w : Fin n // ¬ G.Adj v w} = n - m := by
    rw [Fintype.card_subtype]; simp only [R] at hmR; omega
  let e : {w : Fin n // ¬ G.Adj v w} ≃ Fin (n - m) := Fintype.equivFinOfCardEq hcard_sub
  let f : Fin (n - m) → Fin n := fun i => (e.symm i).1
  have hf : Function.Injective f := fun i j h => e.symm.injective (Subtype.ext h)
  let G' : SimpleGraph (Fin (n - m)) := SimpleGraph.comap f G
  let inst : DecidableRel G'.Adj := Classical.decRel _
  refine ⟨G', inst, ?_, ?_, ?_⟩
  · intro s hs
    apply htf (s.image f)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      have hij : i ≠ j := fun heq => hxy (by rw [heq])
      exact hs.1 hi hj hij
    · rw [Finset.card_image_of_injective _ hf]
      exact hs.2
  · intro i j hij
    have hfij : f i ≠ f j := fun h => hij (hf h)
    have hsub : ((G'.neighborFinset i) ∩ G'.neighborFinset j).map ⟨f, hf⟩
        ⊆ (G.neighborFinset (f i)) ∩ G.neighborFinset (f j) := by
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy
    have hc := Finset.card_le_card hsub
    rw [Finset.card_map] at hc
    calc (((G'.neighborFinset i) ∩ G'.neighborFinset j).card : ℝ)
        ≤ (((G.neighborFinset (f i)) ∩ G.neighborFinset (f j)).card : ℝ) := by exact_mod_cast hc
      _ ≤ C := hcod _ _ hfij
  · intro k' ⟨c'⟩
    let col : Fin n → Fin (k' + 1) := fun w =>
      if h : G.Adj v w then Fin.last k'
      else (c' (e ⟨w, h⟩)).castSucc
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro x y hxy heq
    dsimp only [col] at heq
    by_cases hx : G.Adj v x <;> by_cases hy : G.Adj v y
    · apply htf {v, x, y}
      rw [SimpleGraph.is3Clique_triple_iff]
      exact ⟨hx, hy, hxy⟩
    · simp only [hx, hy, ↓reduceDIte] at heq
      exact (Fin.castSucc_lt_last _).ne heq.symm
    · simp only [hx, hy, ↓reduceDIte] at heq
      exact (Fin.castSucc_lt_last _).ne heq
    · simp only [hx, hy, ↓reduceDIte] at heq
      have hceq : c' (e ⟨x, hx⟩) = c' (e ⟨y, hy⟩) := Fin.castSucc_injective k' heq
      have hadj' : G'.Adj (e ⟨x, hx⟩) (e ⟨y, hy⟩) := by
        simp only [G', SimpleGraph.comap_adj, f, Equiv.symm_apply_apply]
        exact hxy
      exact c'.valid hadj' hceq

end OMA.Erdos1013Opus

namespace OMA.Erdos1013Opus
open Filter

set_option maxHeartbeats 1000000 in
/-- Removal phase + terminal theorem: codegree version without a degree hypothesis. -/
theorem codeg_assembly (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (DF : ℝ → ℝ)
    (hDF : ∀ x, DF x = Real.sqrt (x / Real.log x))
    (hmono : MonotoneOn DF (Set.Ici 16))
    (hmvt : ∀ (n : ℕ) (b : ℝ), 16 ≤ b → b < (n : ℝ) →
      ((n : ℝ) - b) * ((1 - 1 / Real.log b) / (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))))
        ≤ DF n - DF b)
    (N₀ : ℕ) (hDI : ∀ (n : ℕ) (H : SimpleGraph (Fin n)), H.CliqueFree 3 →
      ∃ k : ℕ, H.Colorable k ∧ (k : ℝ) ≤ 3 * (if n < 16 then 0 else DF n) + N₀)
    (hterm : ∀ γ₁ : ℝ, 0 < γ₁ → γ₁ ≤ 1 → ∃ ε₁ > 0, ∃ N₁ : ℕ, ∀ N ≥ N₁,
      ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], G.CliqueFree 3 →
      (∀ v, (G.degree v : ℝ) ≤ Real.sqrt (Real.exp 1 / 2) * Real.sqrt (N * Real.log N)) →
      (∀ u v, u ≠ v → (((G.neighborFinset u) ∩ G.neighborFinset v).card : ℝ)
          ≤ ε₁ * Real.sqrt (N * Real.log N)) →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ₁) * Real.sqrt (N / Real.log N)) :
    ∃ ε > 0, ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      (∀ u v, u ≠ v → (((G.neighborFinset u) ∩ G.neighborFinset v).card : ℝ)
          ≤ ε * Real.sqrt (N * Real.log N)) →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ) * Real.sqrt (N / Real.log N) := by
  obtain ⟨ha, ha2, hainv, hae, hkappa⟩ := a_facts
  set a := Real.sqrt (Real.exp 1 / 2) with ha_def
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hDF0 : ∀ x, 0 ≤ DF x := fun x => by rw [hDF]; exact Real.sqrt_nonneg _
  obtain ⟨ε₁, hε₁, N₁', hT⟩ := hterm (γ / 4) (by positivity) (by linarith)
  have hγ₁0 : 0 < γ / 4 := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (γ / 24) ^ 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ]; nlinarith
  have hsρ : Real.sqrt ρ = γ / 24 := by rw [hρ, Real.sqrt_sq (by positivity)]
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ε₁ * Real.sqrt (ρ / 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact mul_pos hε₁ (Real.sqrt_pos.2 (by positivity))
  refine ⟨ε, hε0, ?_⟩
  -- uniform largeness threshold for the graph size n
  have hlogn2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) / 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  have hevn : ∀ᶠ n : ℕ in atTop, 32 ≤ n ∧ N₁' ≤ n ∧
      2 * a ≤ Real.sqrt ((n : ℝ) / Real.log n) ∧ 1 + 2 / (a * (γ / 4)) ≤ Real.log ((n : ℝ) / 2) :=
    (eventually_ge_atTop 32).and ((eventually_ge_atTop N₁').and
      ((tendsto_q.eventually_ge_atTop _).and (hlogn2.eventually_ge_atTop _)))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hevn
  -- conditions on N
  have hlogN : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevN : ∀ᶠ N : ℕ in atTop, (M₀ : ℝ) / ρ ≤ (N : ℝ) ∧ 16 / ρ ≤ (N : ℝ) ∧
      -2 * Real.log ρ ≤ Real.log (N : ℝ) ∧ -2 * Real.log (2 * ρ) ≤ Real.log (N : ℝ) ∧
      (N₀ : ℝ) / (γ / 4) ≤ Real.sqrt ((N : ℝ) / Real.log N) ∧ (3 : ℝ) ≤ N :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((hlogN.eventually_ge_atTop _).and
      ((hlogN.eventually_ge_atTop _).and ((tendsto_q.eventually_ge_atTop _).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)))))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hevN
  refine ⟨N₁, fun N hN G _ htf hcod => ?_⟩
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := hN₁ N hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) < N := by linarith
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hρN16 : 16 ≤ ρ * N := by rw [div_le_iff₀ hρ0] at F2; linarith
  have hρNM : (M₀ : ℝ) ≤ ρ * N := by rw [div_le_iff₀ hρ0] at F1; linarith
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = ⌈ρ * N⌉₊ := ⟨_, rfl⟩
  have hn₀ge : ρ * N ≤ (n₀ : ℝ) := by rw [hn₀]; exact Nat.le_ceil _
  have hn₀le : (n₀ : ℝ) < ρ * N + 1 := by rw [hn₀]; exact Nat.ceil_lt_add_one (by positivity)
  have hn₀16 : 16 ≤ n₀ := by
    have : (16 : ℝ) ≤ n₀ := by linarith
    exact_mod_cast this
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ε * Real.sqrt ((N : ℝ) * Real.log N) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 * Real.sqrt (2 / Real.exp 1) + γ / 4 := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = 3 * DF (n₀ : ℝ) + N₀ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hB₀0 : 0 ≤ B₀ := by rw [hB₀]; have := hDF0 (n₀ : ℝ); positivity
  -- codegree transfer for large subgraphs
  have hctr : ∀ n : ℕ, n₀ ≤ n → C ≤ ε₁ * Real.sqrt ((n : ℝ) * Real.log n) := by
    intro n hn
    have hnr : ρ * N ≤ (n : ℝ) := le_trans hn₀ge (by exact_mod_cast hn)
    have hρN1 : 1 ≤ ρ * N := by linarith
    have hlogρN : Real.log N / 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.log (ρ * N) ≤ Real.log n := Real.log_le_log (by linarith) hnr
      rw [Real.log_mul hρ0.ne' hNpos.ne'] at h1
      linarith
    have hsq : Real.sqrt (ρ / 2) * Real.sqrt ((N : ℝ) * Real.log N)
        ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      have h0 : 0 ≤ Real.log N / 2 := by positivity
      have : ρ / 2 * ((N : ℝ) * Real.log N) = (ρ * N) * (Real.log N / 2) := by ring
      rw [this]
      exact mul_le_mul hnr hlogρN h0 (by linarith)
    rw [hC, hε, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsq hε₁.le
  have hκa : 2 * Real.sqrt (2 / Real.exp 1) = 2 / a := hkappa
  have claim : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.CliqueFree 3 →
      (∀ i j, i ≠ j → (((H.neighborFinset i) ∩ H.neighborFinset j).card : ℝ) ≤ C) →
      ∃ k : ℕ, H.Colorable k ∧ (k : ℝ) ≤ L * (if n < 16 then 0 else DF n) + B₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H _ htfH hcodH
      have hDFn0 : 0 ≤ (if n < 16 then 0 else DF n) := by
        split_ifs
        · exact le_refl _
        · exact hDF0 _
      by_cases hsmall : n < n₀
      · obtain ⟨k, hk, hkle⟩ := hDI n H htfH
        refine ⟨k, hk, ?_⟩
        have h1 : 3 * (if n < 16 then 0 else DF n) ≤ 3 * DF (n₀ : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          split_ifs with h16
          · exact hDF0 _
          · apply hmono
            · simp only [Set.mem_Ici]; exact_mod_cast (not_lt.mp h16)
            · simp only [Set.mem_Ici]; exact_mod_cast hn₀16
            · exact_mod_cast hsmall.le
        have h2 : 0 ≤ L * (if n < 16 then 0 else DF n) := mul_nonneg hL0 hDFn0
        rw [hB₀]; linarith
      · have hn₀n : n₀ ≤ n := not_lt.1 hsmall
        have hnM : M₀ ≤ n := by
          have : (M₀ : ℝ) ≤ n := le_trans hρNM (le_trans hn₀ge (by exact_mod_cast hn₀n))
          exact_mod_cast this
        obtain ⟨h32, hN1'n, hq2a, hlog2⟩ := hM₀ n hnM
        have hn16 : ¬ n < 16 := by omega
        rw [if_neg hn16]
        have hnr : (32 : ℝ) ≤ n := by exact_mod_cast h32
        have hn1 : (1 : ℝ) < n := by linarith
        have hln : 0 < Real.log (n : ℝ) := Real.log_pos hn1
        have hdn0 : 0 < Real.sqrt ((n : ℝ) * Real.log n) := Real.sqrt_pos.2 (by positivity)
        have hqn0 : 0 < Real.sqrt ((n : ℝ) / Real.log n) := Real.sqrt_pos.2 (by positivity)
        have hdqn := dq_eq hn1
        by_cases hdeg : ∀ v, (H.degree v : ℝ) ≤ a * Real.sqrt ((n : ℝ) * Real.log n)
        · obtain ⟨k, hk, hkle⟩ := hT n hN1'n H htfH hdeg
            (fun u w huw => le_trans (hcodH u w huw) (hctr n hn₀n))
          refine ⟨k, hk, ?_⟩
          rw [← hDF n, ← hL] at hkle
          linarith
        · push Not at hdeg
          obtain ⟨v, hv⟩ := hdeg
          have hmdeg : (Finset.univ.filter (H.Adj v)).card = H.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
          set m := (Finset.univ.filter (H.Adj v)).card with hm_def
          obtain ⟨G', inst', htf', hcod', hlift⟩ := remove_nbhd_codeg H htfH v C hcodH
          have hmr : a * Real.sqrt ((n : ℝ) * Real.log n) < (m : ℝ) := by rw [hmdeg]; exact hv
          have had : a * Real.sqrt ((n : ℝ) * Real.log n) ≤ (n : ℝ) / 2 := by
            have h := mul_le_mul_of_nonneg_right hq2a hdn0.le
            have hqd : Real.sqrt ((n : ℝ) / Real.log n) * Real.sqrt ((n : ℝ) * Real.log n) = n := by
              rw [mul_comm]; exact hdqn
            linarith
          have hm_pos : 0 < m := by
            have : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hmr
            exact_mod_cast this
          have hm_le : m ≤ n := by
            simpa [m] using Finset.card_le_univ (Finset.univ.filter (H.Adj v))
          have hlt : n - m < n := Nat.sub_lt (by omega) hm_pos
          obtain ⟨k', hk', hk'le⟩ := @ih (n - m) hlt G' inst' htf' hcod'
          refine ⟨k' + 1, hlift k' hk', ?_⟩
          obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (n : ℝ) - a * Real.sqrt ((n : ℝ) * Real.log n) := ⟨_, rfl⟩
          have hb16 : 16 ≤ b := by rw [hb]; linarith
          have hbn : b < (n : ℝ) := by rw [hb]; have := mul_pos ha hdn0; linarith
          have hnmb : ((n - m : ℕ) : ℝ) < b := by
            rw [Nat.cast_sub hm_le, hb]; linarith
          have hg_le : (if n - m < 16 then (0 : ℝ) else DF ((n - m : ℕ) : ℝ)) ≤ DF b := by
            split_ifs with h16
            · exact hDF0 _
            · apply hmono
              · simp only [Set.mem_Ici]; exact_mod_cast (not_lt.mp h16)
              · simp only [Set.mem_Ici]; exact hb16
              · exact hnmb.le
          have hmv := hmvt n b hb16 hbn
          have hnb : (n : ℝ) - b = a * Real.sqrt ((n : ℝ) * Real.log n) := by rw [hb]; ring
          rw [hnb] at hmv
          have hmv' : (a / 2) * (1 - 1 / Real.log b) ≤ DF n - DF b := by
            have e : a * Real.sqrt ((n : ℝ) * Real.log n) * ((1 - 1 / Real.log b) /
                (2 * Real.sqrt ((n : ℝ) * Real.log n))) = (a / 2) * (1 - 1 / Real.log b) := by
              field_simp
            linarith
          have hlogb : Real.log ((n : ℝ) / 2) ≤ Real.log b :=
            Real.log_le_log (by positivity) (by rw [hb]; linarith)
          have hag : 0 < a * (γ / 4) := by positivity
          have hlb : 1 + 2 / (a * (γ / 4)) ≤ Real.log b := le_trans hlog2 hlogb
          have hlb0 : 0 < Real.log b := by
            have : 0 < 2 / (a * (γ / 4)) := by positivity
            linarith
          have hx : 1 / Real.log b ≤ (a * (γ / 4)) / (a * (γ / 4) + 2) := by
            rw [div_le_div_iff₀ hlb0 (by positivity)]
            have e : 1 + 2 / (a * (γ / 4)) = (a * (γ / 4) + 2) / (a * (γ / 4)) := by field_simp
            rw [e, div_le_iff₀ hag] at hlb
            linarith
          have hstep : 1 ≤ L * (DF n - DF b) := by
            have h1 : L * ((a / 2) * (1 - 1 / Real.log b)) ≤ L * (DF n - DF b) :=
              mul_le_mul_of_nonneg_left hmv' hL0
            have h2 : 1 ≤ L * ((a / 2) * (1 - 1 / Real.log b)) := by
              rw [hL, hκa]
              have hy : (2 / a + γ / 4) * (a / 2) = 1 + a * (γ / 4) / 2 := by
                field_simp <;> ring
              have hz : 1 - (a * (γ / 4)) / (a * (γ / 4) + 2) = 2 / (a * (γ / 4) + 2) := by
                field_simp <;> ring
              have hw : (1 + a * (γ / 4) / 2) * (2 / (a * (γ / 4) + 2)) = 1 := by
                field_simp <;> ring
              have hpos : 0 ≤ 1 + a * (γ / 4) / 2 := by positivity
              calc (1 : ℝ) = (1 + a * (γ / 4) / 2) * (1 - (a * (γ / 4)) / (a * (γ / 4) + 2)) := by
                    rw [hz, hw]
                _ ≤ (1 + a * (γ / 4) / 2) * (1 - 1 / Real.log b) := by
                    apply mul_le_mul_of_nonneg_left _ hpos; linarith
                _ = (2 / a + γ / 4) * ((a / 2) * (1 - 1 / Real.log b)) := by rw [← hy]; ring
            linarith
          have hcast : ((k' + 1 : ℕ) : ℝ) = (k' : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          have h3 : L * (if n - m < 16 then (0 : ℝ) else DF ((n - m : ℕ) : ℝ)) ≤ L * DF b :=
            mul_le_mul_of_nonneg_left hg_le hL0
          linarith
  obtain ⟨k, hk, hkle⟩ := claim N G htf (fun u w huw => by rw [hC]; exact hcod u w huw)
  refine ⟨k, hk, ?_⟩
  have hN16 : ¬ N < 16 := by
    have : (16 : ℝ) ≤ N := by
      have : ρ * N ≤ N := by nlinarith
      linarith
    have : 16 ≤ N := by exact_mod_cast this
    omega
  rw [if_neg hN16] at hkle
  -- bound B₀
  have hq := Real.sqrt_pos.2 (show (0 : ℝ) < N / Real.log N by positivity)
  have hDFn₀ : DF (n₀ : ℝ) ≤ (γ / 12) * Real.sqrt ((N : ℝ) / Real.log N) := by
    have h2ρ : (n₀ : ℝ) ≤ 2 * ρ * N := by linarith
    have h1 : DF (n₀ : ℝ) ≤ DF (2 * ρ * N) := by
      apply hmono
      · simp only [Set.mem_Ici]; exact_mod_cast hn₀16
      · simp only [Set.mem_Ici]; linarith
      · exact h2ρ
    have hlog2ρ : Real.log N / 2 ≤ Real.log (2 * ρ * N) := by
      rw [Real.log_mul (by positivity) hNpos.ne']; linarith
    have hl2 : 0 < Real.log (2 * ρ * N) := by linarith
    have h2 : DF (2 * ρ * N) ≤ Real.sqrt ((4 * ρ) * ((N : ℝ) / Real.log N)) := by
      rw [hDF]
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ hl2]
      have : (4 * ρ) * ((N : ℝ) / Real.log N) * (Real.log N / 2) = 2 * ρ * N := by field_simp; ring
      have h0 : 0 ≤ (4 * ρ) * ((N : ℝ) / Real.log N) := by positivity
      nlinarith
    have h3 : Real.sqrt ((4 * ρ) * ((N : ℝ) / Real.log N))
        = 2 * Real.sqrt ρ * Real.sqrt ((N : ℝ) / Real.log N) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [h3, hsρ] at h2
    have : 2 * (γ / 24) * Real.sqrt ((N : ℝ) / Real.log N)
        = (γ / 12) * Real.sqrt ((N : ℝ) / Real.log N) := by ring
    linarith
  have hN0 : (N₀ : ℝ) ≤ (γ / 4) * Real.sqrt ((N : ℝ) / Real.log N) := by
    rw [div_le_iff₀ (by positivity)] at F5; linarith
  rw [hL, hB₀] at hkle
  rw [← hDF (N : ℝ)] at hDFn₀ hN0 ⊢
  have h3 : 3 * DF (n₀ : ℝ) ≤ (γ / 4) * DF (N : ℝ) := by linarith
  have hDFN : 0 ≤ DF (N : ℝ) := hDF0 _
  have e1 : (2 * Real.sqrt (2 / Real.exp 1) + γ / 4) * DF (N : ℝ)
      = 2 * Real.sqrt (2 / Real.exp 1) * DF (N : ℝ) + (γ / 4) * DF (N : ℝ) := by ring
  have e2 : (2 * Real.sqrt (2 / Real.exp 1) + γ) * DF (N : ℝ)
      = 2 * Real.sqrt (2 / Real.exp 1) * DF (N : ℝ) + γ * DF (N : ℝ) := by ring
  have hγD : 0 ≤ γ * DF (N : ℝ) := mul_nonneg hγ.le hDFN
  rw [e2]
  linarith


end OMA.Erdos1013Opus

namespace Erdos1104Upper
open OMA.Erdos1013Opus

/-- COROLLARY 2' (fully formal). For every γ ∈ (0,1] there is ε > 0 such that for all large N, every
triangle-free graph on N vertices in which any two distinct vertices have at most ε √(N log N)
common neighbours has chromatic number at most (2√(2/e) + γ) √(N / log N).
(2√(2/e) = 1.7155...; the Davies-Illingworth bound for all triangle-free graphs is 2 + o(1).) -/
theorem codeg_chi_bound (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ ε > 0, ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      (∀ u v, u ≠ v → (((G.neighborFinset u) ∩ G.neighborFinset v).card : ℝ)
          ≤ ε * Real.sqrt (N * Real.log N)) →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ) * Real.sqrt (N / Real.log N) := by
  obtain ⟨N₀, -, hN₀⟩ := di_induction (1 / 4) (by norm_num) (by norm_num)
  refine codeg_assembly γ hγ hγ1 diFun (fun x => rfl) diFun_monotoneOn
    (fun n b hb hbn => diFun_mvt_diff hb hbn) N₀ ?_ (fun γ₁ h0 h1 => smooth_chi_bound γ₁ h0 h1)
  intro n H htf
  obtain ⟨k, hk, hkle⟩ := hN₀ n H htf
  refine ⟨k, hk, ?_⟩
  have : (2 + 4 * (1 / 4 : ℝ)) = 3 := by norm_num
  rw [this] at hkle
  exact hkle

end Erdos1104Upper

namespace OMA.Erdos1013Opus
open Filter

section C4
variable {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- codegree of a pair -/
def cdg (x v : V) : ℕ := ((G.neighborFinset x) ∩ G.neighborFinset v).card

/-- 4-cycle weight at x: Σ_{v ≠ x} c(x,v)(c(x,v)-1)  (= 8 #C4 when summed over x, ordered) -/
def w4 (x : V) : ℕ := ∑ v ∈ Finset.univ.erase x, cdg G x v * (cdg G x v - 1)

/-- total 4-cycle weight -/
def W4 : ℕ := ∑ x, w4 G x

lemma P2_le_of_w4 (Δ : ℝ) (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) (x : V) :
    P2 G x ≤ 2 * Δ ^ 2 + (w4 G x : ℝ) := by
  have hΔ0 : 0 ≤ Δ := le_trans (Nat.cast_nonneg _) (hdeg x)
  unfold P2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hself : (((G.neighborFinset x) ∩ G.neighborFinset x).card : ℝ) ^ 2 ≤ Δ ^ 2 := by
    rw [Finset.inter_self, SimpleGraph.card_neighborFinset_eq_degree]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hdeg x) 2
  have hsplit : ∀ v ∈ Finset.univ.erase x,
      (((G.neighborFinset x) ∩ G.neighborFinset v).card : ℝ) ^ 2
        = ((cdg G x v * (cdg G x v - 1) : ℕ) : ℝ) + (cdg G x v : ℝ) := by
    intro v _
    unfold cdg
    rcases Nat.eq_zero_or_pos ((G.neighborFinset x ∩ G.neighborFinset v).card) with h | h
    · rw [h]; simp
    · push_cast [Nat.cast_sub h]
      ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hw : ∑ v ∈ Finset.univ.erase x, ((cdg G x v * (cdg G x v - 1) : ℕ) : ℝ) = (w4 G x : ℝ) := by
    unfold w4; push_cast; rfl
  have hc : ∑ v ∈ Finset.univ.erase x, (cdg G x v : ℝ) ≤ Δ ^ 2 := by
    calc ∑ v ∈ Finset.univ.erase x, (cdg G x v : ℝ)
        ≤ ∑ v, (((G.neighborFinset x) ∩ G.neighborFinset v).card : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          intro _ _ _; exact Nat.cast_nonneg _
      _ = ∑ w ∈ G.neighborFinset x, (G.degree w : ℝ) := sum_codeg G x
      _ ≤ ∑ w ∈ G.neighborFinset x, Δ := Finset.sum_le_sum (fun w _ => hdeg w)
      _ = (G.degree x : ℝ) * Δ := by
          rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ Δ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (hdeg x) hΔ0
  rw [hw]
  linarith

/-- LEMMA D, 4-cycle form: vertices with large 4-cycle weight are put in the bad set. -/
theorem lemmaD_C4 [Nonempty V] (htf : G.CliqueFree 3) (t : ℕ) (ht : 1 ≤ t) (Δ θ lam Q : ℝ)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) (hΔ : ((t : ℝ) + 1) * Δ ≤ Fintype.card V)
    (hθ : 0 < θ) (hlam : 0 < lam) (hW : (W4 G : ℝ) ≤ Q) (hQ : Q / θ < Fintype.card V)
    (KM KD : ℕ → ℕ)
    (hKM : ∀ (D : ℕ) {W : Type uV} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.CliqueFree 3 → (∀ w, (Finset.univ.filter (H.Adj w)).card ≤ D) →
        H.Colorable (KM D))
    (hKD : ∀ (m : ℕ) {W : Type uV} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.CliqueFree 3 → Fintype.card W ≤ m → H.Colorable (KD m)) :
    G.Colorable (t + KM ⌊Δ * (1 - Δ / Fintype.card V) ^ t + lam⌋₊
      + KD ⌊Q / θ + t * (2 * Δ ^ 2 + θ) / lam ^ 2⌋₊) := by
  set T : Finset V := Finset.univ.filter (fun x => (w4 G x : ℝ) ≤ θ) with hT
  have hTc : ((Tᶜ.card : ℕ) : ℝ) ≤ Q / θ := by
    have hsub : ∀ x ∈ Tᶜ, θ < (w4 G x : ℝ) := by
      intro x hx
      rw [Finset.mem_compl, hT, Finset.mem_filter] at hx
      push Not at hx
      exact hx (Finset.mem_univ x)
    have h1 : θ * (Tᶜ.card : ℝ) ≤ ∑ x ∈ Tᶜ, (w4 G x : ℝ) := by
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun x hx => (hsub x hx).le)
    have h2 : ∑ x ∈ Tᶜ, (w4 G x : ℝ) ≤ (W4 G : ℝ) := by
      unfold W4; push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.cast_nonneg _)
    rw [le_div_iff₀ hθ]
    linarith
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : (Tᶜ.card : ℝ) = Fintype.card V := by rw [h]; simp
    linarith
  obtain ⟨R, Bad, hRdeg, hBad, hcol⟩ := lemmaD_struct G htf T hTne t ht Δ hdeg hΔ
    (2 * Δ ^ 2 + θ) lam hlam (fun x hx => by
      have h1 := P2_le_of_w4 G Δ hdeg x
      have h2 : (w4 G x : ℝ) ≤ θ := (Finset.mem_filter.1 hx).2
      linarith)
  apply hcol
  · apply hKM
    · exact htf.comap ⟨SimpleGraph.Copy.induce G (R : Set V)⟩
    · intro w
      have hw := hRdeg w.1 w.2
      have : (Finset.univ.filter ((G.induce (R : Set V)).Adj w)).card
          = ((G.neighborFinset w.1) ∩ R).card := by
        apply Finset.card_bij (fun u _ => u.1)
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj] at hu
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          exact ⟨hu, u.2⟩
        · intro u _ u' _ h; exact Subtype.ext h
        · intro y hy
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
          refine ⟨⟨y, hy.2⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj]
          exact hy.1
      rw [this]
      exact Nat.le_floor hw
  · apply hKD
    · exact htf.comap ⟨SimpleGraph.Copy.induce G (Bad : Set V)⟩
    · have hc : Fintype.card ((Bad : Set V)) = Bad.card := by
        simp only [Finset.coe_sort_coe, Fintype.card_coe]
      rw [hc]
      apply Nat.le_floor
      linarith

end C4

set_option maxHeartbeats 1000000 in
/-- MAIN ASSEMBLY, 4-cycle form (terminal step of Theorem 2). -/
theorem smooth_assembly_C4 (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (Δ₀ N₀ : ℕ) (hΔ₀ : 3 ≤ Δ₀)
    (hKM : ∀ (D : ℕ) {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.CliqueFree 3 → (∀ w, (Finset.univ.filter (H.Adj w)).card ≤ D) →
        H.Colorable (Nat.ceil ((1 + γ / 8) * ((max D Δ₀ : ℕ) : ℝ) / Real.log ((max D Δ₀ : ℕ) : ℝ))))
    (hKD : ∀ (m : ℕ) {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.CliqueFree 3 → Fintype.card W ≤ m →
        H.Colorable ⌊(2 + 4 * (γ / 8)) * (if m < 16 then 0 else Real.sqrt ((m : ℝ) / Real.log m))
          + N₀⌋₊) :
    ∃ ε > 0, ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      (∀ v, (G.degree v : ℝ) ≤ Real.sqrt (Real.exp 1 / 2) * Real.sqrt (N * Real.log N)) →
      ((W4 G : ℕ) : ℝ) ≤ ε * N * Real.sqrt (N * Real.log N) ^ 3 →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ) * Real.sqrt (N / Real.log N) := by
  obtain ⟨ha, ha2, hainv, hae, hkappa⟩ := a_facts
  set a := Real.sqrt (Real.exp 1 / 2) with ha_def
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  set δ := γ / 8 with hδ
  set γ' := γ / 32 with hγ'
  set c := γ ^ 2 / 256 with hc
  set εθ := c * a * γ' ^ 2 / 4 with hεθ
  set ε := εθ * c / 2 with hε
  have hγ'0 : 0 < γ' := by positivity
  have hc0 : 0 < c := by positivity
  have hεθ0 : 0 < εθ := by positivity
  have hε0 : 0 < ε := by positivity
  refine ⟨ε, hε0, ?_⟩
  -- eventual conditions
  have hq := tendsto_q
  have hd := tendsto_d
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlog1p : 0 < Real.log (1 + γ') := Real.log_pos (by linarith)
  have hev : ∀ᶠ N : ℕ in atTop,
      2 * a ≤ Real.sqrt ((N : ℝ) / Real.log N) ∧
      2 * a / Real.log (1 + γ') ≤ Real.sqrt ((N : ℝ) / Real.log N) ∧
      (Δ₀ : ℝ) ≤ (a / Real.exp 1) * Real.sqrt ((N : ℝ) * Real.log N) ∧
      -2 * Real.log (a / Real.exp 1) ≤ Real.log (Real.log (N : ℝ)) ∧
      2 * a ^ 2 / εθ ≤ Real.sqrt ((N : ℝ) * Real.log N) ∧
      16 / c ≤ (N : ℝ) ∧
      -2 * Real.log c ≤ Real.log (N : ℝ) ∧
      ((N₀ : ℝ) + 2) / (γ / 8) ≤ Real.sqrt ((N : ℝ) / Real.log N) ∧
      (3 : ℝ) ≤ (N : ℝ) := by
    have hae0 : 0 < a / Real.exp 1 := div_pos ha he
    refine (hq.eventually_ge_atTop (2 * a)).and ((hq.eventually_ge_atTop _).and
      (((hd.eventually_ge_atTop ((Δ₀ : ℝ) / (a / Real.exp 1)))).mono (fun N hN => ?_) |>.and
      ((hloglog.eventually_ge_atTop _).and ((hd.eventually_ge_atTop _).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((hlog.eventually_ge_atTop _).and
      ((hq.eventually_ge_atTop _).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop _))))))))
    rw [div_le_iff₀ hae0] at hN
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hev
  refine ⟨N₁, fun N hN G _ htf hdeg hcod => ?_⟩
  obtain ⟨E1, E2, E3, E4, E5, E6, E7, E8, E9⟩ := hN₁ N hN
  set d := Real.sqrt ((N : ℝ) * Real.log N) with hd_def
  set q := Real.sqrt ((N : ℝ) / Real.log N) with hq_def
  have hN1 : (1 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hdq : d * q = N := dq_eq hN1
  have hdlog : d / Real.log N = q := d_div_log hN1
  have hd0 : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  -- the number of centres
  have hqa2 : (2 : ℝ) ≤ q / a := by rw [le_div_iff₀ ha]; linarith
  have hfl : 2 ≤ ⌊q / a⌋₊ := Nat.le_floor (by exact_mod_cast hqa2)
  set t := ⌊q / a⌋₊ - 1 with ht_def
  have ht1 : 1 ≤ t := by omega
  have htq : (t : ℝ) + 1 ≤ q / a := by
    have h1 : t + 1 = ⌊q / a⌋₊ := by omega
    have h2 : ((⌊q / a⌋₊ : ℕ) : ℝ) ≤ q / a := Nat.floor_le (by positivity)
    rw [← h1] at h2; push_cast at h2; exact h2
  have htlow : q / a - 2 ≤ (t : ℝ) := by
    have h1 : q / a < (⌊q / a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (t : ℝ) = (⌊q / a⌋₊ : ℝ) - 1 := by
      rw [ht_def, Nat.cast_sub (by omega)]; simp
    rw [h2]; linarith
  -- degree bound and the condition (t+1) Δ ≤ N
  set Δ := a * d with hΔ_def
  have hΔ0 : 0 < Δ := mul_pos ha hd0
  have hcardN : (Fintype.card (Fin N) : ℝ) = N := by simp
  have hΔN : ((t : ℝ) + 1) * Δ ≤ Fintype.card (Fin N) := by
    rw [hcardN]
    calc ((t : ℝ) + 1) * Δ ≤ (q / a) * Δ := mul_le_mul_of_nonneg_right htq hΔ0.le
      _ = d * q := by rw [hΔ_def]; field_simp
      _ = N := hdq
  have hne : Nonempty (Fin N) := ⟨⟨0, by
    have : (3 : ℝ) ≤ N := E9
    have : 3 ≤ N := by exact_mod_cast this
    omega⟩⟩
  have hlam0 : 0 < γ' * d := mul_pos hγ'0 hd0
  have hd3 : 0 < d ^ 3 := by positivity
  have hQ : ε * N * d ^ 3 / (εθ * d ^ 3) < (Fintype.card (Fin N) : ℝ) := by
    rw [hcardN]
    have e : ε * N * d ^ 3 / (εθ * d ^ 3) = (c / 2) * N := by rw [hε]; field_simp
    rw [e]
    have hc2 : c / 2 < 1 := by rw [hc]; nlinarith
    nlinarith
  have hcol := lemmaD_C4 G htf t ht1 Δ (εθ * d ^ 3) (γ' * d) (ε * N * d ^ 3) hdeg hΔN
    (by positivity) hlam0 hcod hQ _ _ hKM hKD
  refine ⟨_, hcol, ?_⟩
  clear hcol
  -- bound for the residual (Molloy) term
  have hΔN' : Δ / (Fintype.card (Fin N) : ℝ) = a / q := by
    rw [hcardN, hΔ_def, ← hdq]; field_simp
  have haq0 : 0 ≤ a / q := by positivity
  have haq1 : a / q ≤ 1 := by rw [div_le_one hq0]; linarith
  obtain ⟨B, hB_def⟩ : ∃ B, B = Δ * (1 - Δ / (Fintype.card (Fin N) : ℝ)) ^ t := ⟨_, rfl⟩
  rw [← hB_def]
  have hexp : Real.exp (2 * a / q) ≤ 1 + γ' := by
    have h1 : 2 * a / q ≤ Real.log (1 + γ') := by
      rw [div_le_iff₀ hq0]
      rw [div_le_iff₀ hlog1p] at E2
      linarith
    calc Real.exp (2 * a / q) ≤ Real.exp (Real.log (1 + γ')) := Real.exp_le_exp.2 h1
      _ = 1 + γ' := Real.exp_log (by linarith)
  have hB : B ≤ (a / Real.exp 1) * d * (1 + γ') := by
    rw [hB_def, hΔN']
    have h1 := one_sub_pow_le_exp t haq0 haq1
    have h2 : -((t : ℝ) * (a / q)) ≤ -1 + 2 * a / q := by
      have : (q / a - 2) * (a / q) ≤ (t : ℝ) * (a / q) := mul_le_mul_of_nonneg_right htlow haq0
      have e1 : (q / a - 2) * (a / q) = 1 - 2 * a / q := by field_simp
      linarith
    have h3 : Real.exp (-((t : ℝ) * (a / q))) ≤ Real.exp (-1) * (1 + γ') := by
      calc Real.exp (-((t : ℝ) * (a / q))) ≤ Real.exp (-1 + 2 * a / q) := Real.exp_le_exp.2 h2
        _ = Real.exp (-1) * Real.exp (2 * a / q) := by rw [Real.exp_add]
        _ ≤ Real.exp (-1) * (1 + γ') := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    have h4 : (1 - a / q) ^ t ≤ Real.exp (-1) * (1 + γ') := le_trans h1 h3
    have h5 : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg]; ring
    calc Δ * (1 - a / q) ^ t ≤ Δ * (Real.exp (-1) * (1 + γ')) :=
          mul_le_mul_of_nonneg_left h4 hΔ0.le
      _ = (a / Real.exp 1) * d * (1 + γ') := by rw [h5, hΔ_def]; ring
  obtain ⟨D1, hD1_def⟩ : ∃ D1, D1 = (a / Real.exp 1 + 2 * γ') * d := ⟨_, rfl⟩
  have hae1 : a / Real.exp 1 ≤ 1 := by linarith
  have hBl : B + γ' * d ≤ D1 := by
    have e1 : (a / Real.exp 1) * d * (1 + γ') = (a / Real.exp 1) * d + (a / Real.exp 1) * (γ' * d) := by
      ring
    have e2 : (a / Real.exp 1) * (γ' * d) ≤ γ' * d := by
      have := mul_le_mul_of_nonneg_right hae1 hlam0.le; linarith
    have e3 : D1 = (a / Real.exp 1) * d + 2 * (γ' * d) := by rw [hD1_def]; ring
    linarith
  obtain ⟨D', hD'_def⟩ : ∃ D', D' = max ⌊B + γ' * d⌋₊ Δ₀ := ⟨_, rfl⟩
  rw [← hD'_def]
  have hD'le : (D' : ℝ) ≤ D1 := by
    rw [hD'_def, Nat.cast_max]
    apply max_le
    · have hB0 : 0 ≤ B := by
        rw [hB_def, hΔN']; exact mul_nonneg hΔ0.le (pow_nonneg (by linarith) t)
      exact le_trans (Nat.floor_le (by linarith)) hBl
    · have : (a / Real.exp 1) * d ≤ D1 := by
        have e : D1 = (a / Real.exp 1) * d + 2 * γ' * d := by rw [hD1_def]; ring
        have : 0 ≤ 2 * γ' * d := by positivity
        linarith
      linarith
  have hD'ge : Real.exp 1 ≤ (D' : ℝ) := by
    have : (Δ₀ : ℝ) ≤ D' := by rw [hD'_def]; exact_mod_cast le_max_right _ _
    have h3 : (3 : ℝ) ≤ Δ₀ := by exact_mod_cast hΔ₀
    linarith
  have hlogd : Real.log d = (Real.log N + Real.log (Real.log N)) / 2 := by
    rw [hd_def, Real.log_sqrt (by positivity), Real.log_mul (by positivity) hlogN.ne']
  have hlogD1 : Real.log N / 2 ≤ Real.log D1 := by
    have hae0 : 0 < a / Real.exp 1 := div_pos ha he
    have h1 : (a / Real.exp 1) * d ≤ D1 := by
      have e : D1 = (a / Real.exp 1) * d + 2 * γ' * d := by rw [hD1_def]; ring
      have : 0 ≤ 2 * γ' * d := by positivity
      linarith
    have h2 : Real.log ((a / Real.exp 1) * d) ≤ Real.log D1 :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul hae0.ne' hd0.ne', hlogd] at h2
    linarith
  have hKMbound : ((Nat.ceil ((1 + γ / 8) * (D' : ℝ) / Real.log (D' : ℝ)) : ℕ) : ℝ)
      ≤ (1 + γ / 8) * (2 * (a / Real.exp 1 + 2 * γ') * q) + 1 := by
    have hlogD' : 0 < Real.log (D' : ℝ) := by
      have : (1 : ℝ) < D' := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact Real.log_pos this
    have h1 : (D' : ℝ) / Real.log D' ≤ D1 / Real.log D1 := div_log_mono hD'ge hD'le
    have hD1pos : 0 < D1 := by linarith
    have h2 : D1 / Real.log D1 ≤ 2 * (a / Real.exp 1 + 2 * γ') * q := by
      have hlD1 : 0 < Real.log D1 := by linarith
      rw [div_le_iff₀ hlD1]
      have e1 : D1 = (a / Real.exp 1 + 2 * γ') * (q * Real.log N) := by
        rw [hD1_def, ← hdlog]; field_simp
      have hk : 0 ≤ a / Real.exp 1 + 2 * γ' := by positivity
      have e2 : q * Real.log N ≤ 2 * q * Real.log D1 := by
        have := mul_le_mul_of_nonneg_left hlogD1 hq0.le
        linarith
      calc D1 = (a / Real.exp 1 + 2 * γ') * (q * Real.log N) := e1
        _ ≤ (a / Real.exp 1 + 2 * γ') * (2 * q * Real.log D1) := mul_le_mul_of_nonneg_left e2 hk
        _ = 2 * (a / Real.exp 1 + 2 * γ') * q * Real.log D1 := by ring
    have h12 : (D' : ℝ) / Real.log D' ≤ 2 * (a / Real.exp 1 + 2 * γ') * q := le_trans h1 h2
    have hg8 : (0 : ℝ) ≤ 1 + γ / 8 := by linarith
    have h3 : (1 + γ / 8) * (D' : ℝ) / Real.log (D' : ℝ)
        ≤ (1 + γ / 8) * (2 * (a / Real.exp 1 + 2 * γ') * q) := by
      have e : (1 + γ / 8) * (D' : ℝ) / Real.log (D' : ℝ) = (1 + γ / 8) * ((D' : ℝ) / Real.log D') := by
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h12 hg8
    have h0 : (0 : ℝ) ≤ (1 + γ / 8) * (D' : ℝ) / Real.log (D' : ℝ) := by
      apply div_nonneg (mul_nonneg hg8 (Nat.cast_nonneg _)) hlogD'.le
    have h4 := Nat.ceil_lt_add_one h0
    linarith
  -- bound for the bad-part (Davies-Illingworth) term
  obtain ⟨M', hM'⟩ : ∃ M', M' = ε * N * d ^ 3 / (εθ * d ^ 3)
      + (t : ℝ) * (2 * Δ ^ 2 + εθ * d ^ 3) / (γ' * d) ^ 2 := ⟨_, rfl⟩
  rw [← hM']
  have hεd : 2 * a ^ 2 ≤ εθ * d := by rw [div_le_iff₀ hεθ0] at E5; linarith
  have hM'le : M' ≤ c * N := by
    have e0 : ε * N * d ^ 3 / (εθ * d ^ 3) = (c / 2) * N := by rw [hε]; field_simp
    have e1 : (t : ℝ) * (2 * Δ ^ 2 + εθ * d ^ 3) / (γ' * d) ^ 2
        = (t : ℝ) * (2 * a ^ 2 + εθ * d) / γ' ^ 2 := by
      rw [hΔ_def]; field_simp
    have ht' : (t : ℝ) ≤ q / a := by linarith
    have h1 : 2 * a ^ 2 + εθ * d ≤ 2 * (εθ * d) := by linarith
    have h2 : (t : ℝ) * (2 * a ^ 2 + εθ * d) ≤ (q / a) * (2 * (εθ * d)) := by
      have hx : 0 ≤ 2 * a ^ 2 + εθ * d := by positivity
      calc (t : ℝ) * (2 * a ^ 2 + εθ * d) ≤ (q / a) * (2 * a ^ 2 + εθ * d) :=
            mul_le_mul_of_nonneg_right ht' hx
        _ ≤ (q / a) * (2 * (εθ * d)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have e2 : (q / a) * (2 * (εθ * d)) / γ' ^ 2 = (c / 2) * N := by
      rw [hεθ, ← hdq]; field_simp; ring
    have h3 : (t : ℝ) * (2 * a ^ 2 + εθ * d) / γ' ^ 2 ≤ (q / a) * (2 * (εθ * d)) / γ' ^ 2 :=
      div_le_div_of_nonneg_right h2 (by positivity)
    rw [hM', e0, e1]
    linarith
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊M'⌋₊ := ⟨_, rfl⟩
  rw [← hm]
  have hM'0 : 0 ≤ M' := by rw [hM']; positivity
  have hmle : (m : ℝ) ≤ c * N := by rw [hm]; exact le_trans (Nat.floor_le hM'0) hM'le
  have hcN : 16 ≤ c * N := by rw [div_le_iff₀ hc0] at E6; linarith
  have hDF : (if m < 16 then (0 : ℝ) else Real.sqrt ((m : ℝ) / Real.log m)) ≤ (γ / 11) * q := by
    split_ifs with hm16
    · positivity
    · have hm16' : (16 : ℝ) ≤ m := by
        have h := not_lt.mp hm16
        have h2 : ((16 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h
        simpa using h2
      have he16 : Real.exp 1 ≤ (m : ℝ) := by linarith
      have h1 : (m : ℝ) / Real.log m ≤ (c * N) / Real.log (c * N) := div_log_mono he16 hmle
      have hlogcN : Real.log N / 2 ≤ Real.log (c * N) := by
        rw [Real.log_mul hc0.ne' (by positivity)]; linarith
      have hlogcN0 : 0 < Real.log (c * N) := by linarith
      have h2 : (c * N) / Real.log (c * N) ≤ (2 * c) * ((N : ℝ) / Real.log N) := by
        rw [div_le_iff₀ hlogcN0]
        have : (2 * c) * ((N : ℝ) / Real.log N) * Real.log (c * N)
            ≥ (2 * c) * ((N : ℝ) / Real.log N) * (Real.log N / 2) := by
          apply mul_le_mul_of_nonneg_left hlogcN (by positivity)
        have e : (2 * c) * ((N : ℝ) / Real.log N) * (Real.log N / 2) = c * N := by
          field_simp
        linarith
      have h3 : Real.sqrt ((m : ℝ) / Real.log m) ≤ Real.sqrt ((2 * c) * ((N : ℝ) / Real.log N)) :=
        Real.sqrt_le_sqrt (le_trans h1 h2)
      have h4 : Real.sqrt ((2 * c) * ((N : ℝ) / Real.log N)) = Real.sqrt (2 * c) * q := by
        rw [Real.sqrt_mul (by positivity)]
      have h5 : Real.sqrt (2 * c) ≤ γ / 11 := by
        rw [show γ / 11 = Real.sqrt ((γ / 11) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
        apply Real.sqrt_le_sqrt
        rw [hc]
        have e1 : 2 * (γ ^ 2 / 256) = γ ^ 2 / 128 := by ring
        have e2 : (γ / 11) ^ 2 = γ ^ 2 / 121 := by ring
        have h7 : γ ^ 2 / 128 ≤ γ ^ 2 / 121 :=
          div_le_div_of_nonneg_left (sq_nonneg γ) (by norm_num) (by norm_num)
        rw [e1, e2]; exact h7
      calc Real.sqrt ((m : ℝ) / Real.log m) ≤ Real.sqrt (2 * c) * q := by rw [← h4]; exact h3
        _ ≤ (γ / 11) * q := mul_le_mul_of_nonneg_right h5 hq0.le
  have hKDbound : ((⌊(2 + 4 * δ) * (if m < 16 then (0 : ℝ) else Real.sqrt ((m : ℝ) / Real.log m))
      + N₀⌋₊ : ℕ) : ℝ) ≤ (2 + 4 * δ) * ((γ / 11) * q) + N₀ := by
    have h0 : 0 ≤ (2 + 4 * δ) * (if m < 16 then (0 : ℝ) else Real.sqrt ((m : ℝ) / Real.log m))
        + N₀ := by
      apply add_nonneg _ (Nat.cast_nonneg _)
      apply mul_nonneg (by positivity)
      split_ifs <;> positivity
    have h1 := Nat.floor_le h0
    have h2 : (2 + 4 * δ) * (if m < 16 then (0 : ℝ) else Real.sqrt ((m : ℝ) / Real.log m))
        ≤ (2 + 4 * δ) * ((γ / 11) * q) := mul_le_mul_of_nonneg_left hDF (by positivity)
    linarith
  -- final count
  push_cast
  have hKM' : ((Nat.ceil ((1 + δ) * (D' : ℝ) / Real.log (D' : ℝ)) : ℕ) : ℝ)
      ≤ (1 + δ) * (2 * (a / Real.exp 1 + 2 * γ') * q) + 1 := hKMbound
  have hkap : 2 * Real.sqrt (2 / Real.exp 1) = 1 / a + 2 * (a / Real.exp 1) := by
    rw [hkappa, show (2 : ℝ) / a = 1 / a + 1 / a by ring, hainv]; ring
  have ht' : (t : ℝ) ≤ q / a - 1 := by linarith
  have hr : a / Real.exp 1 ≤ 1 / 2 := hae
  have hδ8 : δ = γ / 8 := hδ
  have hγ32 : γ' = γ / 32 := hγ'
  have hN0 : (N₀ : ℝ) ≤ (γ / 8) * q - 2 := by
    rw [div_le_iff₀ (by positivity)] at E8; linarith
  have hδq : 0 ≤ δ * q := by positivity
  have f1 : 2 * δ * (a / Real.exp 1) * q ≤ δ * q := by
    have h := mul_le_mul_of_nonneg_left (show 2 * (a / Real.exp 1) ≤ 1 by linarith) hδq
    calc 2 * δ * (a / Real.exp 1) * q = δ * q * (2 * (a / Real.exp 1)) := by ring
      _ ≤ δ * q * 1 := h
      _ = δ * q := by ring
  have f2 : 4 * γ' * (1 + δ) * q ≤ (9 / 64) * γ * q := by
    have hg : 0 ≤ (γ / 8) * q := by positivity
    have h1 : 1 + δ ≤ 9 / 8 := by rw [hδ8]; linarith
    calc 4 * γ' * (1 + δ) * q = ((γ / 8) * q) * (1 + δ) := by rw [hγ32]; ring
      _ ≤ ((γ / 8) * q) * (9 / 8) := mul_le_mul_of_nonneg_left h1 hg
      _ = (9 / 64) * γ * q := by ring
  have f3 : (2 + 4 * δ) * ((γ / 11) * q) ≤ (5 / 22) * γ * q := by
    have hg : 0 ≤ (γ / 11) * q := by positivity
    have h1 : 2 + 4 * δ ≤ 5 / 2 := by rw [hδ8]; linarith
    calc (2 + 4 * δ) * ((γ / 11) * q) ≤ (5 / 2) * ((γ / 11) * q) := mul_le_mul_of_nonneg_right h1 hg
      _ = (5 / 22) * γ * q := by ring
  have hqa : q / a = (1 / a) * q := by ring
  have e1 : (1 + δ) * (2 * (a / Real.exp 1 + 2 * γ') * q)
      = 2 * (a / Real.exp 1) * q + 2 * δ * (a / Real.exp 1) * q + 4 * γ' * (1 + δ) * q := by ring
  have hdq' : δ * q = (γ / 8) * q := by rw [hδ8]
  have hγq : 0 ≤ γ * q := by positivity
  rw [hkap]
  have efin : (1 / a + 2 * (a / Real.exp 1) + γ) * q
      = (1 / a) * q + 2 * (a / Real.exp 1) * q + γ * q := by ring
  rw [efin]
  linarith [ht', hKM', e1, f1, f2, hKDbound, f3, hN0, hqa, hdq', hγq]


lemma remove_nbhd_W4 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (v : Fin n) :
    let m := (Finset.univ.filter (G.Adj v)).card
    ∃ (G' : SimpleGraph (Fin (n - m))) (_ : DecidableRel G'.Adj), G'.CliqueFree 3 ∧
      W4 G' ≤ W4 G ∧
      ∀ k' : ℕ, G'.Colorable k' → G.Colorable (k' + 1) := by
  intro m
  let R := Finset.univ.filter (fun w : Fin n => ¬ G.Adj v w)
  have hmR : m + R.card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun w => G.Adj v w)
    simpa [m, R] using h
  have hcard_sub : Fintype.card {w : Fin n // ¬ G.Adj v w} = n - m := by
    rw [Fintype.card_subtype]; simp only [R] at hmR; omega
  let e : {w : Fin n // ¬ G.Adj v w} ≃ Fin (n - m) := Fintype.equivFinOfCardEq hcard_sub
  let f : Fin (n - m) → Fin n := fun i => (e.symm i).1
  have hf : Function.Injective f := fun i j h => e.symm.injective (Subtype.ext h)
  let G' : SimpleGraph (Fin (n - m)) := SimpleGraph.comap f G
  let inst : DecidableRel G'.Adj := Classical.decRel _
  refine ⟨G', inst, ?_, ?_, ?_⟩
  · intro s hs
    apply htf (s.image f)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      have hij : i ≠ j := fun heq => hxy (by rw [heq])
      exact hs.1 hi hj hij
    · rw [Finset.card_image_of_injective _ hf]
      exact hs.2
  · have hc : ∀ i j : Fin (n - m), cdg G' i j ≤ cdg G (f i) (f j) := by
      intro i j
      have hsub : ((G'.neighborFinset i) ∩ G'.neighborFinset j).map ⟨f, hf⟩
          ⊆ (G.neighborFinset (f i)) ∩ G.neighborFinset (f j) := by
        intro x hx
        rw [Finset.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy ⊢
        exact hy
      have hcc := Finset.card_le_card hsub
      rw [Finset.card_map] at hcc
      exact hcc
    have hg : ∀ a b : ℕ, a ≤ b → a * (a - 1) ≤ b * (b - 1) :=
      fun a b h => Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
    unfold W4 w4
    calc ∑ i, ∑ j ∈ Finset.univ.erase i, cdg G' i j * (cdg G' i j - 1)
        ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, cdg G (f i) (f j) * (cdg G (f i) (f j) - 1) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hg _ _ (hc i j)))
      _ ≤ ∑ i, ∑ y ∈ Finset.univ.erase (f i), cdg G (f i) y * (cdg G (f i) y - 1) := by
          apply Finset.sum_le_sum; intro i _
          have hsub : (Finset.univ.erase i).map ⟨f, hf⟩ ⊆ Finset.univ.erase (f i) := by
            intro y hy
            rw [Finset.mem_map] at hy
            obtain ⟨j, hj, rfl⟩ := hy
            rw [Finset.mem_erase] at hj ⊢
            exact ⟨fun h => hj.1 (hf h), Finset.mem_univ _⟩
          calc ∑ j ∈ Finset.univ.erase i, cdg G (f i) (f j) * (cdg G (f i) (f j) - 1)
              = ∑ y ∈ (Finset.univ.erase i).map ⟨f, hf⟩, cdg G (f i) y * (cdg G (f i) y - 1) := by
                rw [Finset.sum_map]; rfl
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = ∑ x ∈ Finset.univ.map ⟨f, hf⟩, ∑ y ∈ Finset.univ.erase x, cdg G x y * (cdg G x y - 1) := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ x, ∑ y ∈ Finset.univ.erase x, cdg G x y * (cdg G x y - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  · intro k' ⟨c'⟩
    let col : Fin n → Fin (k' + 1) := fun w =>
      if h : G.Adj v w then Fin.last k'
      else (c' (e ⟨w, h⟩)).castSucc
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro x y hxy heq
    dsimp only [col] at heq
    by_cases hx : G.Adj v x <;> by_cases hy : G.Adj v y
    · apply htf {v, x, y}
      rw [SimpleGraph.is3Clique_triple_iff]
      exact ⟨hx, hy, hxy⟩
    · simp only [hx, hy, ↓reduceDIte] at heq
      exact (Fin.castSucc_lt_last _).ne heq.symm
    · simp only [hx, hy, ↓reduceDIte] at heq
      exact (Fin.castSucc_lt_last _).ne heq
    · simp only [hx, hy, ↓reduceDIte] at heq
      have hceq : c' (e ⟨x, hx⟩) = c' (e ⟨y, hy⟩) := Fin.castSucc_injective k' heq
      have hadj' : G'.Adj (e ⟨x, hx⟩) (e ⟨y, hy⟩) := by
        simp only [G', SimpleGraph.comap_adj, f, Equiv.symm_apply_apply]
        exact hxy
      exact c'.valid hadj' hceq


set_option maxHeartbeats 1000000 in
/-- Removal phase + terminal theorem: codegree version without a degree hypothesis. -/
theorem c4_assembly (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (DF : ℝ → ℝ)
    (hDF : ∀ x, DF x = Real.sqrt (x / Real.log x))
    (hmono : MonotoneOn DF (Set.Ici 16))
    (hmvt : ∀ (n : ℕ) (b : ℝ), 16 ≤ b → b < (n : ℝ) →
      ((n : ℝ) - b) * ((1 - 1 / Real.log b) / (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))))
        ≤ DF n - DF b)
    (N₀ : ℕ) (hDI : ∀ (n : ℕ) (H : SimpleGraph (Fin n)), H.CliqueFree 3 →
      ∃ k : ℕ, H.Colorable k ∧ (k : ℝ) ≤ 3 * (if n < 16 then 0 else DF n) + N₀)
    (hterm : ∀ γ₁ : ℝ, 0 < γ₁ → γ₁ ≤ 1 → ∃ ε₁ > 0, ∃ N₁ : ℕ, ∀ N ≥ N₁,
      ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], G.CliqueFree 3 →
      (∀ v, (G.degree v : ℝ) ≤ Real.sqrt (Real.exp 1 / 2) * Real.sqrt (N * Real.log N)) →
      ((W4 G : ℕ) : ℝ) ≤ ε₁ * N * Real.sqrt (N * Real.log N) ^ 3 →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ₁) * Real.sqrt (N / Real.log N)) :
    ∃ ε > 0, ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      ((W4 G : ℕ) : ℝ) ≤ ε * N * Real.sqrt (N * Real.log N) ^ 3 →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ) * Real.sqrt (N / Real.log N) := by
  obtain ⟨ha, ha2, hainv, hae, hkappa⟩ := a_facts
  set a := Real.sqrt (Real.exp 1 / 2) with ha_def
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hDF0 : ∀ x, 0 ≤ DF x := fun x => by rw [hDF]; exact Real.sqrt_nonneg _
  obtain ⟨ε₁, hε₁, N₁', hT⟩ := hterm (γ / 4) (by positivity) (by linarith)
  have hγ₁0 : 0 < γ / 4 := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (γ / 24) ^ 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ]; nlinarith
  have hsρ : Real.sqrt ρ = γ / 24 := by rw [hρ, Real.sqrt_sq (by positivity)]
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ε₁ * ρ * Real.sqrt (ρ / 2) ^ 3 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]; exact mul_pos (mul_pos hε₁ hρ0) (pow_pos (Real.sqrt_pos.2 (by positivity)) 3)
  refine ⟨ε, hε0, ?_⟩
  -- uniform largeness threshold for the graph size n
  have hlogn2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) / 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  have hevn : ∀ᶠ n : ℕ in atTop, 32 ≤ n ∧ N₁' ≤ n ∧
      2 * a ≤ Real.sqrt ((n : ℝ) / Real.log n) ∧ 1 + 2 / (a * (γ / 4)) ≤ Real.log ((n : ℝ) / 2) :=
    (eventually_ge_atTop 32).and ((eventually_ge_atTop N₁').and
      ((tendsto_q.eventually_ge_atTop _).and (hlogn2.eventually_ge_atTop _)))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hevn
  -- conditions on N
  have hlogN : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevN : ∀ᶠ N : ℕ in atTop, (M₀ : ℝ) / ρ ≤ (N : ℝ) ∧ 16 / ρ ≤ (N : ℝ) ∧
      -2 * Real.log ρ ≤ Real.log (N : ℝ) ∧ -2 * Real.log (2 * ρ) ≤ Real.log (N : ℝ) ∧
      (N₀ : ℝ) / (γ / 4) ≤ Real.sqrt ((N : ℝ) / Real.log N) ∧ (3 : ℝ) ≤ N :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((hlogN.eventually_ge_atTop _).and
      ((hlogN.eventually_ge_atTop _).and ((tendsto_q.eventually_ge_atTop _).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)))))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hevN
  refine ⟨N₁, fun N hN G _ htf hcod => ?_⟩
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := hN₁ N hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) < N := by linarith
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hρN16 : 16 ≤ ρ * N := by rw [div_le_iff₀ hρ0] at F2; linarith
  have hρNM : (M₀ : ℝ) ≤ ρ * N := by rw [div_le_iff₀ hρ0] at F1; linarith
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = ⌈ρ * N⌉₊ := ⟨_, rfl⟩
  have hn₀ge : ρ * N ≤ (n₀ : ℝ) := by rw [hn₀]; exact Nat.le_ceil _
  have hn₀le : (n₀ : ℝ) < ρ * N + 1 := by rw [hn₀]; exact Nat.ceil_lt_add_one (by positivity)
  have hn₀16 : 16 ≤ n₀ := by
    have : (16 : ℝ) ≤ n₀ := by linarith
    exact_mod_cast this
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ε * N * Real.sqrt ((N : ℝ) * Real.log N) ^ 3 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 * Real.sqrt (2 / Real.exp 1) + γ / 4 := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = 3 * DF (n₀ : ℝ) + N₀ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hB₀0 : 0 ≤ B₀ := by rw [hB₀]; have := hDF0 (n₀ : ℝ); positivity
  -- codegree transfer for large subgraphs
  have hctr : ∀ n : ℕ, n₀ ≤ n → C ≤ ε₁ * n * Real.sqrt ((n : ℝ) * Real.log n) ^ 3 := by
    intro n hn
    have hnr : ρ * N ≤ (n : ℝ) := le_trans hn₀ge (by exact_mod_cast hn)
    have hρN1 : 1 ≤ ρ * N := by linarith
    have hlogρN : Real.log N / 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.log (ρ * N) ≤ Real.log n := Real.log_le_log (by linarith) hnr
      rw [Real.log_mul hρ0.ne' hNpos.ne'] at h1
      linarith
    have hsq : Real.sqrt (ρ / 2) * Real.sqrt ((N : ℝ) * Real.log N)
        ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      have h0 : 0 ≤ Real.log N / 2 := by positivity
      have : ρ / 2 * ((N : ℝ) * Real.log N) = (ρ * N) * (Real.log N / 2) := by ring
      rw [this]
      exact mul_le_mul hnr hlogρN h0 (by linarith)
    have hs0 : 0 ≤ Real.sqrt (ρ / 2) * Real.sqrt ((N : ℝ) * Real.log N) := by positivity
    have hcube := pow_le_pow_left₀ hs0 hsq 3
    have hρN0 : 0 ≤ ρ * N := by positivity
    have hprod := mul_le_mul hnr hcube (by positivity) (by positivity)
    rw [hC, hε]
    have e : ε₁ * ρ * Real.sqrt (ρ / 2) ^ 3 * N * Real.sqrt ((N : ℝ) * Real.log N) ^ 3
        = ε₁ * ((ρ * N) * (Real.sqrt (ρ / 2) * Real.sqrt ((N : ℝ) * Real.log N)) ^ 3) := by ring
    rw [e]
    calc ε₁ * ((ρ * N) * (Real.sqrt (ρ / 2) * Real.sqrt ((N : ℝ) * Real.log N)) ^ 3)
        ≤ ε₁ * ((n : ℝ) * Real.sqrt ((n : ℝ) * Real.log n) ^ 3) :=
          mul_le_mul_of_nonneg_left hprod hε₁.le
      _ = ε₁ * n * Real.sqrt ((n : ℝ) * Real.log n) ^ 3 := by ring
  have hκa : 2 * Real.sqrt (2 / Real.exp 1) = 2 / a := hkappa
  have claim : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.CliqueFree 3 →
      ((W4 H : ℕ) : ℝ) ≤ C →
      ∃ k : ℕ, H.Colorable k ∧ (k : ℝ) ≤ L * (if n < 16 then 0 else DF n) + B₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H _ htfH hcodH
      have hDFn0 : 0 ≤ (if n < 16 then 0 else DF n) := by
        split_ifs
        · exact le_refl _
        · exact hDF0 _
      by_cases hsmall : n < n₀
      · obtain ⟨k, hk, hkle⟩ := hDI n H htfH
        refine ⟨k, hk, ?_⟩
        have h1 : 3 * (if n < 16 then 0 else DF n) ≤ 3 * DF (n₀ : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          split_ifs with h16
          · exact hDF0 _
          · apply hmono
            · simp only [Set.mem_Ici]; exact_mod_cast (not_lt.mp h16)
            · simp only [Set.mem_Ici]; exact_mod_cast hn₀16
            · exact_mod_cast hsmall.le
        have h2 : 0 ≤ L * (if n < 16 then 0 else DF n) := mul_nonneg hL0 hDFn0
        rw [hB₀]; linarith
      · have hn₀n : n₀ ≤ n := not_lt.1 hsmall
        have hnM : M₀ ≤ n := by
          have : (M₀ : ℝ) ≤ n := le_trans hρNM (le_trans hn₀ge (by exact_mod_cast hn₀n))
          exact_mod_cast this
        obtain ⟨h32, hN1'n, hq2a, hlog2⟩ := hM₀ n hnM
        have hn16 : ¬ n < 16 := by omega
        rw [if_neg hn16]
        have hnr : (32 : ℝ) ≤ n := by exact_mod_cast h32
        have hn1 : (1 : ℝ) < n := by linarith
        have hln : 0 < Real.log (n : ℝ) := Real.log_pos hn1
        have hdn0 : 0 < Real.sqrt ((n : ℝ) * Real.log n) := Real.sqrt_pos.2 (by positivity)
        have hqn0 : 0 < Real.sqrt ((n : ℝ) / Real.log n) := Real.sqrt_pos.2 (by positivity)
        have hdqn := dq_eq hn1
        by_cases hdeg : ∀ v, (H.degree v : ℝ) ≤ a * Real.sqrt ((n : ℝ) * Real.log n)
        · obtain ⟨k, hk, hkle⟩ := hT n hN1'n H htfH hdeg (le_trans hcodH (hctr n hn₀n))
          refine ⟨k, hk, ?_⟩
          rw [← hDF n, ← hL] at hkle
          linarith
        · push Not at hdeg
          obtain ⟨v, hv⟩ := hdeg
          have hmdeg : (Finset.univ.filter (H.Adj v)).card = H.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
          set m := (Finset.univ.filter (H.Adj v)).card with hm_def
          obtain ⟨G', inst', htf', hW', hlift⟩ := remove_nbhd_W4 H htfH v
          have hcod' : ((W4 G' : ℕ) : ℝ) ≤ C := le_trans (by exact_mod_cast hW') hcodH
          have hmr : a * Real.sqrt ((n : ℝ) * Real.log n) < (m : ℝ) := by rw [hmdeg]; exact hv
          have had : a * Real.sqrt ((n : ℝ) * Real.log n) ≤ (n : ℝ) / 2 := by
            have h := mul_le_mul_of_nonneg_right hq2a hdn0.le
            have hqd : Real.sqrt ((n : ℝ) / Real.log n) * Real.sqrt ((n : ℝ) * Real.log n) = n := by
              rw [mul_comm]; exact hdqn
            linarith
          have hm_pos : 0 < m := by
            have : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hmr
            exact_mod_cast this
          have hm_le : m ≤ n := by
            simpa [m] using Finset.card_le_univ (Finset.univ.filter (H.Adj v))
          have hlt : n - m < n := Nat.sub_lt (by omega) hm_pos
          obtain ⟨k', hk', hk'le⟩ := @ih (n - m) hlt G' inst' htf' hcod'
          refine ⟨k' + 1, hlift k' hk', ?_⟩
          obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (n : ℝ) - a * Real.sqrt ((n : ℝ) * Real.log n) := ⟨_, rfl⟩
          have hb16 : 16 ≤ b := by rw [hb]; linarith
          have hbn : b < (n : ℝ) := by rw [hb]; have := mul_pos ha hdn0; linarith
          have hnmb : ((n - m : ℕ) : ℝ) < b := by
            rw [Nat.cast_sub hm_le, hb]; linarith
          have hg_le : (if n - m < 16 then (0 : ℝ) else DF ((n - m : ℕ) : ℝ)) ≤ DF b := by
            split_ifs with h16
            · exact hDF0 _
            · apply hmono
              · simp only [Set.mem_Ici]; exact_mod_cast (not_lt.mp h16)
              · simp only [Set.mem_Ici]; exact hb16
              · exact hnmb.le
          have hmv := hmvt n b hb16 hbn
          have hnb : (n : ℝ) - b = a * Real.sqrt ((n : ℝ) * Real.log n) := by rw [hb]; ring
          rw [hnb] at hmv
          have hmv' : (a / 2) * (1 - 1 / Real.log b) ≤ DF n - DF b := by
            have e : a * Real.sqrt ((n : ℝ) * Real.log n) * ((1 - 1 / Real.log b) /
                (2 * Real.sqrt ((n : ℝ) * Real.log n))) = (a / 2) * (1 - 1 / Real.log b) := by
              field_simp
            linarith
          have hlogb : Real.log ((n : ℝ) / 2) ≤ Real.log b :=
            Real.log_le_log (by positivity) (by rw [hb]; linarith)
          have hag : 0 < a * (γ / 4) := by positivity
          have hlb : 1 + 2 / (a * (γ / 4)) ≤ Real.log b := le_trans hlog2 hlogb
          have hlb0 : 0 < Real.log b := by
            have : 0 < 2 / (a * (γ / 4)) := by positivity
            linarith
          have hx : 1 / Real.log b ≤ (a * (γ / 4)) / (a * (γ / 4) + 2) := by
            rw [div_le_div_iff₀ hlb0 (by positivity)]
            have e : 1 + 2 / (a * (γ / 4)) = (a * (γ / 4) + 2) / (a * (γ / 4)) := by field_simp
            rw [e, div_le_iff₀ hag] at hlb
            linarith
          have hstep : 1 ≤ L * (DF n - DF b) := by
            have h1 : L * ((a / 2) * (1 - 1 / Real.log b)) ≤ L * (DF n - DF b) :=
              mul_le_mul_of_nonneg_left hmv' hL0
            have h2 : 1 ≤ L * ((a / 2) * (1 - 1 / Real.log b)) := by
              rw [hL, hκa]
              have hy : (2 / a + γ / 4) * (a / 2) = 1 + a * (γ / 4) / 2 := by
                field_simp <;> ring
              have hz : 1 - (a * (γ / 4)) / (a * (γ / 4) + 2) = 2 / (a * (γ / 4) + 2) := by
                field_simp <;> ring
              have hw : (1 + a * (γ / 4) / 2) * (2 / (a * (γ / 4) + 2)) = 1 := by
                field_simp <;> ring
              have hpos : 0 ≤ 1 + a * (γ / 4) / 2 := by positivity
              calc (1 : ℝ) = (1 + a * (γ / 4) / 2) * (1 - (a * (γ / 4)) / (a * (γ / 4) + 2)) := by
                    rw [hz, hw]
                _ ≤ (1 + a * (γ / 4) / 2) * (1 - 1 / Real.log b) := by
                    apply mul_le_mul_of_nonneg_left _ hpos; linarith
                _ = (2 / a + γ / 4) * ((a / 2) * (1 - 1 / Real.log b)) := by rw [← hy]; ring
            linarith
          have hcast : ((k' + 1 : ℕ) : ℝ) = (k' : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          have h3 : L * (if n - m < 16 then (0 : ℝ) else DF ((n - m : ℕ) : ℝ)) ≤ L * DF b :=
            mul_le_mul_of_nonneg_left hg_le hL0
          linarith
  obtain ⟨k, hk, hkle⟩ := claim N G htf (by rw [hC]; exact hcod)
  refine ⟨k, hk, ?_⟩
  have hN16 : ¬ N < 16 := by
    have : (16 : ℝ) ≤ N := by
      have : ρ * N ≤ N := by nlinarith
      linarith
    have : 16 ≤ N := by exact_mod_cast this
    omega
  rw [if_neg hN16] at hkle
  -- bound B₀
  have hq := Real.sqrt_pos.2 (show (0 : ℝ) < N / Real.log N by positivity)
  have hDFn₀ : DF (n₀ : ℝ) ≤ (γ / 12) * Real.sqrt ((N : ℝ) / Real.log N) := by
    have h2ρ : (n₀ : ℝ) ≤ 2 * ρ * N := by linarith
    have h1 : DF (n₀ : ℝ) ≤ DF (2 * ρ * N) := by
      apply hmono
      · simp only [Set.mem_Ici]; exact_mod_cast hn₀16
      · simp only [Set.mem_Ici]; linarith
      · exact h2ρ
    have hlog2ρ : Real.log N / 2 ≤ Real.log (2 * ρ * N) := by
      rw [Real.log_mul (by positivity) hNpos.ne']; linarith
    have hl2 : 0 < Real.log (2 * ρ * N) := by linarith
    have h2 : DF (2 * ρ * N) ≤ Real.sqrt ((4 * ρ) * ((N : ℝ) / Real.log N)) := by
      rw [hDF]
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ hl2]
      have : (4 * ρ) * ((N : ℝ) / Real.log N) * (Real.log N / 2) = 2 * ρ * N := by field_simp; ring
      have h0 : 0 ≤ (4 * ρ) * ((N : ℝ) / Real.log N) := by positivity
      nlinarith
    have h3 : Real.sqrt ((4 * ρ) * ((N : ℝ) / Real.log N))
        = 2 * Real.sqrt ρ * Real.sqrt ((N : ℝ) / Real.log N) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [h3, hsρ] at h2
    have : 2 * (γ / 24) * Real.sqrt ((N : ℝ) / Real.log N)
        = (γ / 12) * Real.sqrt ((N : ℝ) / Real.log N) := by ring
    linarith
  have hN0 : (N₀ : ℝ) ≤ (γ / 4) * Real.sqrt ((N : ℝ) / Real.log N) := by
    rw [div_le_iff₀ (by positivity)] at F5; linarith
  rw [hL, hB₀] at hkle
  rw [← hDF (N : ℝ)] at hDFn₀ hN0 ⊢
  have h3 : 3 * DF (n₀ : ℝ) ≤ (γ / 4) * DF (N : ℝ) := by linarith
  have hDFN : 0 ≤ DF (N : ℝ) := hDF0 _
  have e1 : (2 * Real.sqrt (2 / Real.exp 1) + γ / 4) * DF (N : ℝ)
      = 2 * Real.sqrt (2 / Real.exp 1) * DF (N : ℝ) + (γ / 4) * DF (N : ℝ) := by ring
  have e2 : (2 * Real.sqrt (2 / Real.exp 1) + γ) * DF (N : ℝ)
      = 2 * Real.sqrt (2 / Real.exp 1) * DF (N : ℝ) + γ * DF (N : ℝ) := by ring
  have hγD : 0 ≤ γ * DF (N : ℝ) := mul_nonneg hγ.le hDFN
  rw [e2]
  linarith


end OMA.Erdos1013Opus

namespace Erdos1104Upper
open OMA.Erdos1013Opus

/-- Terminal form, 4-cycle version. -/
theorem smooth_chi_bound_C4 (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ ε > 0, ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      (∀ v, (G.degree v : ℝ) ≤ Real.sqrt (Real.exp 1 / 2) * Real.sqrt (N * Real.log N)) →
      ((W4 G : ℕ) : ℝ) ≤ ε * N * Real.sqrt (N * Real.log N) ^ 3 →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ) * Real.sqrt (N / Real.log N) := by
  obtain ⟨Δ₀, hM⟩ := molloy_blackbox (γ / 8) (by positivity) (by linarith)
  obtain ⟨N₀, hD⟩ := di_blackbox (γ / 8) (by positivity) (by linarith)
  exact smooth_assembly_C4 γ hγ hγ1 (max Δ₀ 3) N₀ (le_max_right _ _)
    (fun D W _ _ H _ htf hdeg => hM (max Δ₀ 3) (le_max_left _ _) D H htf hdeg)
    (fun m W _ _ H _ htf hcard => by
      have := hD m H htf hcard
      simpa [diFun] using this)

/-- THEOREM 2 (fully formal, 4-cycle form). For every γ ∈ (0,1] there is ε > 0 such that for all
large N, every triangle-free graph on N vertices whose 4-cycle weight
W4 = Σ_{x ≠ v} c(x,v)(c(x,v)-1) (= 8 · #4-cycles) is at most ε N (N log N)^{3/2}
has chromatic number at most (2√(2/e) + γ) √(N / log N). -/
theorem c4_chi_bound (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ ε > 0, ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      ((W4 G : ℕ) : ℝ) ≤ ε * N * Real.sqrt (N * Real.log N) ^ 3 →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ) * Real.sqrt (N / Real.log N) := by
  obtain ⟨N₀, -, hN₀⟩ := di_induction (1 / 4) (by norm_num) (by norm_num)
  refine c4_assembly γ hγ hγ1 diFun (fun x => rfl) diFun_monotoneOn
    (fun n b hb hbn => diFun_mvt_diff hb hbn) N₀ ?_ (fun γ₁ h0 h1 => smooth_chi_bound_C4 γ₁ h0 h1)
  intro n H htf
  obtain ⟨k, hk, hkle⟩ := hN₀ n H htf
  refine ⟨k, hk, ?_⟩
  have : (2 + 4 * (1 / 4 : ℝ)) = 3 := by norm_num
  rw [this] at hkle
  exact hkle

end Erdos1104Upper

namespace OMA.Erdos1013Opus
open Finset

section UncoveredS
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- uncovered vertices of a set S -/
noncomputable def uncS {t : ℕ} (c : Fin t → V) (S : Finset V) : ℝ := ∑ w ∈ S, indU G c w

lemma E_uncS (S : Finset V) (t : ℕ) (p : V → ℝ) (hp : ∑ x, p x = 1) :
    ∑ c : Fin t → V, wt p c * uncS G c S
      = ∑ w ∈ S, (1 - ∑ x ∈ G.neighborFinset w, p x) ^ t := by
  unfold uncS
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun w _ => E_indU G t p hp w)

lemma E_uncS_sq (S : Finset V) (t : ℕ) (p : V → ℝ) (hp : ∑ x, p x = 1) :
    ∑ c : Fin t → V, wt p c * uncS G c S ^ 2
      = ∑ w ∈ S, ∑ w' ∈ S,
          (1 - ∑ x ∈ G.neighborFinset w ∪ G.neighborFinset w', p x) ^ t := by
  have h : ∀ c : Fin t → V, wt p c * uncS G c S ^ 2
      = ∑ w ∈ S, ∑ w' ∈ S, wt p c * (indU G c w * indU G c w') := by
    intro c
    rw [uncS, sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun c _ => h c), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w' _
  simp only [indU_mul]
  exact sum_wt_avoid t p hp _

/-- second moment about the mean -/
lemma var_uncS (S : Finset V) (t : ℕ) (p : V → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) :
    ∑ c : Fin t → V, wt p c * (uncS G c S
        - ∑ w ∈ S, (1 - ∑ x ∈ G.neighborFinset w, p x) ^ t) ^ 2
      ≤ t * ∑ w ∈ S, ∑ w' ∈ S,
          ∑ x ∈ G.neighborFinset w ∩ G.neighborFinset w', p x := by
  set m := ∑ w ∈ S, (1 - ∑ x ∈ G.neighborFinset w, p x) ^ t with hm
  have expand : ∑ c : Fin t → V, wt p c * (uncS G c S - m) ^ 2
      = ∑ c : Fin t → V, wt p c * uncS G c S ^ 2 - 2 * m * ∑ c : Fin t → V, wt p c * uncS G c S
        + m ^ 2 * ∑ c : Fin t → V, wt p c := by
    calc ∑ c : Fin t → V, wt p c * (uncS G c S - m) ^ 2
        = ∑ c : Fin t → V, (wt p c * uncS G c S ^ 2 - 2 * m * (wt p c * uncS G c S)
            + m ^ 2 * wt p c) := Finset.sum_congr rfl (fun c _ => by ring)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [expand, E_uncS_sq G S t p hp, E_uncS G S t p hp, sum_wt t p hp, ← hm]
  have msq : m ^ 2 = ∑ w ∈ S, ∑ w' ∈ S,
      (1 - ∑ x ∈ G.neighborFinset w, p x) ^ t * (1 - ∑ x ∈ G.neighborFinset w', p x) ^ t := by
    rw [hm, sq, Finset.sum_mul_sum]
  have : ∑ w ∈ S, ∑ w' ∈ S,
          (1 - ∑ x ∈ G.neighborFinset w ∪ G.neighborFinset w', p x) ^ t - 2 * m * m + m ^ 2 * 1
      = ∑ w ∈ S, ∑ w' ∈ S,
          ((1 - ∑ x ∈ G.neighborFinset w ∪ G.neighborFinset w', p x) ^ t
            - (1 - ∑ x ∈ G.neighborFinset w, p x) ^ t * (1 - ∑ x ∈ G.neighborFinset w', p x) ^ t) := by
    have e2 : 2 * m * m = 2 * m ^ 2 := by ring
    rw [e2, mul_one, msq]
    simp only [Finset.sum_sub_distrib]
    ring
  rw [this, Finset.mul_sum]
  apply Finset.sum_le_sum; intro w _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro w' _
  exact cov_bound t p hp0 hp _ _

lemma double_countS (S : Finset V) (p : V → ℝ) :
    ∑ w ∈ S, ∑ w' ∈ S,
        ∑ x ∈ G.neighborFinset w ∩ G.neighborFinset w', p x
      = ∑ x, p x * ((G.neighborFinset x ∩ S).card : ℝ) ^ 2 := by
  have h1 : ∀ w w' : V, ∑ x ∈ G.neighborFinset w ∩ G.neighborFinset w', p x
      = ∑ x, p x * ((if G.Adj w x then 1 else 0) * (if G.Adj w' x then 1 else 0)) := by
    intro w w'
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => x ∈ G.neighborFinset w ∩ G.neighborFinset w')]
    have hz : ∑ x ∈ Finset.univ.filter (fun x => ¬ (x ∈ G.neighborFinset w ∩ G.neighborFinset w')),
        p x * ((if G.Adj w x then (1:ℝ) else 0) * (if G.Adj w' x then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
      by_cases h1 : G.Adj w x
      · rw [if_pos h1, if_neg (fun h2 => hx.2 ⟨h1, h2⟩)]; ring
      · rw [if_neg h1]; ring
    rw [hz, add_zero]
    have hf : Finset.univ.filter (fun x => x ∈ G.neighborFinset w ∩ G.neighborFinset w')
        = G.neighborFinset w ∩ G.neighborFinset w' := by ext x; simp
    rw [hf]
    apply Finset.sum_congr rfl; intro x hx
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
    rw [if_pos hx.1, if_pos hx.2]; ring
  simp only [h1]
  have hcard : ∀ x, ((G.neighborFinset x ∩ S).card : ℝ)
      = ∑ w ∈ S, (if G.Adj w x then 1 else 0) := by
    intro x
    rw [Finset.sum_boole]
    congr 1
    have : S.filter (fun w => G.Adj w x) = G.neighborFinset x ∩ S := by
      ext w; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_inter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
    rw [this]
  have rhs : ∑ x, p x * ((G.neighborFinset x ∩ S).card : ℝ) ^ 2
      = ∑ x, ∑ w ∈ S, ∑ w' ∈ S,
          p x * ((if G.Adj w x then (1:ℝ) else 0) * (if G.Adj w' x then 1 else 0)) := by
    apply Finset.sum_congr rfl; intro x _
    rw [hcard x, sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.mul_sum]
  rw [rhs]
  calc ∑ w ∈ S, ∑ w' ∈ S, ∑ x,
        p x * ((if G.Adj w x then (1:ℝ) else 0) * (if G.Adj w' x then 1 else 0))
      = ∑ w ∈ S, ∑ x, ∑ w' ∈ S,
        p x * ((if G.Adj w x then (1:ℝ) else 0) * (if G.Adj w' x then 1 else 0)) := by
        apply Finset.sum_congr rfl; intro w _; exact Finset.sum_comm
    _ = _ := Finset.sum_comm


end UncoveredS
end OMA.Erdos1013Opus

namespace OMA.Erdos1013Opus
open Finset

section MinHash
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- z is the ρ-first element of S -/
def IsFirst (ρ : V ≃ Fin (Fintype.card V)) (S : Finset V) (z : V) : Prop :=
  z ∈ S ∧ ∀ y ∈ S, ρ z ≤ ρ y

instance (ρ : V ≃ Fin (Fintype.card V)) (S : Finset V) (z : V) : Decidable (IsFirst ρ S z) := by
  unfold IsFirst; infer_instance

lemma isFirst_unique {ρ : V ≃ Fin (Fintype.card V)} {S : Finset V} {z z' : V}
    (h : IsFirst ρ S z) (h' : IsFirst ρ S z') : z = z' := by
  have h1 := h.2 z' h'.1
  have h2 := h'.2 z h.1
  exact ρ.injective (le_antisymm h1 h2)

lemma exists_first (ρ : V ≃ Fin (Fintype.card V)) {S : Finset V} (hS : S.Nonempty) :
    ∃ z, IsFirst ρ S z := by
  obtain ⟨z, hz, hmin⟩ := S.exists_min_image ρ hS
  exact ⟨z, hz, hmin⟩

/-- swapping two elements of S moves the first element -/
lemma isFirst_swap {ρ : V ≃ Fin (Fintype.card V)} {S : Finset V} {z z' : V}
    (hz' : z' ∈ S) (h : IsFirst ρ S z) : IsFirst ((Equiv.swap z z').trans ρ) S z' := by
  refine ⟨hz', fun y hy => ?_⟩
  simp only [Equiv.trans_apply, Equiv.swap_apply_right]
  by_cases hyz : y = z
  · subst hyz; rw [Equiv.swap_apply_left]; exact h.2 z' hz'
  · by_cases hyz' : y = z'
    · subst hyz'; rw [Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hyz hyz']; exact h.2 y hy

/-- all elements of S are equally likely to come first -/
lemma card_isFirst_eq {S : Finset V} {z z' : V} (hz : z ∈ S) (hz' : z' ∈ S) :
    (univ.filter (fun ρ : V ≃ Fin (Fintype.card V) => IsFirst ρ S z)).card
      = (univ.filter (fun ρ : V ≃ Fin (Fintype.card V) => IsFirst ρ S z')).card := by
  apply Finset.card_bij (fun ρ _ => (Equiv.swap z z').trans ρ)
  · intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ ⊢
    exact isFirst_swap hz' hρ
  · intro ρ₁ _ ρ₂ _ h
    ext w
    have := congrArg (fun f => f (Equiv.swap z z' w)) (congrArg Equiv.toFun h)
    simp at this
    rw [this]
  · intro σ hσ
    refine ⟨(Equiv.swap z z').trans σ, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      have := isFirst_swap (ρ := σ) hz hσ
      rwa [Equiv.swap_comm] at this
    · ext w; simp [Equiv.swap_apply_self]

/-- P(z comes first in S) = 1/|S| -/
lemma card_isFirst_mul {S : Finset V} {z : V} (hz : z ∈ S) :
    (univ.filter (fun ρ : V ≃ Fin (Fintype.card V) => IsFirst ρ S z)).card * S.card
      = Fintype.card (V ≃ Fin (Fintype.card V)) := by
  have hne : S.Nonempty := ⟨z, hz⟩
  have hpart : ∑ z' ∈ S, (univ.filter (fun ρ : V ≃ Fin (Fintype.card V) => IsFirst ρ S z')).card
      = Fintype.card (V ≃ Fin (Fintype.card V)) := by
    rw [← Finset.card_biUnion]
    · have hU : (S.biUnion fun z' => univ.filter
          (fun ρ : V ≃ Fin (Fintype.card V) => IsFirst ρ S z')) = univ := by
        ext ρ
        simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
        obtain ⟨z', hz'⟩ := exists_first ρ hne
        exact ⟨z', hz'.1, hz'⟩
      rw [hU, Finset.card_univ]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro ρ ha hb
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact hab (isFirst_unique ha hb)
  rw [← hpart, Finset.sum_congr rfl (fun z' hz'' => card_isFirst_eq hz'' hz), Finset.sum_const,
    smul_eq_mul, mul_comm]

/-- first in S and in S' (z in both) iff first in S ∪ S' -/
lemma isFirst_union_iff {ρ : V ≃ Fin (Fintype.card V)} {S S' : Finset V} {z : V}
    (hz : z ∈ S) (hz' : z ∈ S') :
    (IsFirst ρ S z ∧ IsFirst ρ S' z) ↔ IsFirst ρ (S ∪ S') z := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨mem_union_left _ hz, fun y hy => ?_⟩
    rcases mem_union.1 hy with h | h
    · exact h1.2 y h
    · exact h2.2 y h
  · intro h
    exact ⟨⟨hz, fun y hy => h.2 y (mem_union_left _ hy)⟩,
      ⟨hz', fun y hy => h.2 y (mem_union_right _ hy)⟩⟩


section Pivot
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- MinHash pivot: the ρ-first neighbour (u itself if isolated) -/
noncomputable def piv (ρ : V ≃ Fin (Fintype.card V)) (u : V) : V :=
  if h : (G.neighborFinset u).Nonempty then Classical.choose (exists_first ρ h) else u

lemma piv_spec (ρ : V ≃ Fin (Fintype.card V)) {u : V} (h : (G.neighborFinset u).Nonempty) :
    IsFirst ρ (G.neighborFinset u) (piv G ρ u) := by
  unfold piv; rw [dif_pos h]; exact Classical.choose_spec (exists_first ρ h)

lemma piv_eq_iff (ρ : V ≃ Fin (Fintype.card V)) {u z : V} (hz : z ∈ G.neighborFinset u) :
    piv G ρ u = z ↔ IsFirst ρ (G.neighborFinset u) z := by
  have h : (G.neighborFinset u).Nonempty := ⟨z, hz⟩
  constructor
  · intro e; rw [← e]; exact piv_spec G ρ h
  · intro hf; exact isFirst_unique (piv_spec G ρ h) hf

/-- size of the intersection of N(v) with the block of w -/
noncomputable def blockMeet (ρ : V ≃ Fin (Fintype.card V)) (v w : V) : ℕ :=
  ((G.neighborFinset v).filter (fun c' => piv G ρ c' = piv G ρ w)).card

/-- L1: adjacent vertices in a triangle-free graph never share a pivot -/
lemma piv_ne_of_adj (htf : G.CliqueFree 3) (ρ : V ≃ Fin (Fintype.card V)) {v w : V}
    (hvw : G.Adj v w) : piv G ρ v ≠ piv G ρ w := by
  intro h
  have hv : (G.neighborFinset v).Nonempty := ⟨w, by simpa using hvw⟩
  have hw : (G.neighborFinset w).Nonempty := ⟨v, by simpa using hvw.symm⟩
  have h1 := (piv_spec G ρ hv).1
  have h2 := (piv_spec G ρ hw).1
  rw [h] at h1
  rw [SimpleGraph.mem_neighborFinset] at h1 h2
  apply htf {piv G ρ w, v, w}
  rw [SimpleGraph.is3Clique_triple_iff]
  exact ⟨h1.symm, h2.symm, hvw⟩

/-- ONE-ROUND CAPTURE: if c has many 'good' neighbours z (each adjacent to >= M₀ vertices of a chunk
C ⊆ N(v)), then with probability >= β |good| / (2 deg c), β = deg c/(deg c + Δ), the block of c meets
N(v) in >= β M₀ / 2 vertices. -/
lemma capture_count (v c : V) (C : Finset V) (hC : C ⊆ G.neighborFinset v) (Δ : ℝ)
    (hdeg : ∀ u, (G.degree u : ℝ) ≤ Δ) (Zg : Finset V) (hZg : Zg ⊆ G.neighborFinset c)
    (M₀ : ℝ) (hM₀ : 0 < M₀) (hgood : ∀ z ∈ Zg, M₀ ≤ ((G.neighborFinset z ∩ C).card : ℝ))
    (hdc : 0 < G.degree c) :
    ((G.degree c : ℝ) / (G.degree c + Δ)) * (Zg.card : ℝ) / (2 * G.degree c)
        * (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ)
      ≤ ((univ.filter (fun ρ : V ≃ Fin (Fintype.card V) =>
          ((G.degree c : ℝ) / (G.degree c + Δ)) * M₀ / 2 ≤ (blockMeet G ρ v c : ℝ))).card : ℝ) := by
  have hdc0' : (0 : ℝ) < (G.degree c : ℝ) := by exact_mod_cast hdc
  set Ω := (univ : Finset (V ≃ Fin (Fintype.card V)))
  set NF := (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) with hNF
  set dc := (G.degree c : ℝ) with hdc_def
  have hdc0 : 0 < dc := hdc0'
  have hΔ0 : 0 ≤ Δ := le_trans (Nat.cast_nonneg _) (hdeg c)
  set β := dc / (dc + Δ) with hβ
  have hβ0 : 0 < β := div_pos hdc0 (by linarith)
  -- event E_z and the good event
  let E : V → Finset (V ≃ Fin (Fintype.card V)) := fun z => Ω.filter (fun ρ => piv G ρ c = z)
  let X : V → (V ≃ Fin (Fintype.card V)) → ℕ := fun z ρ =>
    ((G.neighborFinset z ∩ C).filter (fun c' => piv G ρ c' = z)).card
  have hEcard : ∀ z ∈ Zg, ((E z).card : ℝ) * dc = NF := by
    intro z hz
    have hzc : z ∈ G.neighborFinset c := hZg hz
    have : E z = Ω.filter (fun ρ => IsFirst ρ (G.neighborFinset c) z) := by
      ext ρ; simp only [E, mem_filter]; rw [piv_eq_iff G ρ hzc]
    rw [this, hdc_def, ← SimpleGraph.card_neighborFinset_eq_degree, hNF]
    have h := card_isFirst_mul (V := V) hzc
    exact_mod_cast h
  -- first moment of X on E_z
  have hfirst : ∀ z ∈ Zg, β * ((G.neighborFinset z ∩ C).card : ℝ) * (E z).card
      ≤ ∑ ρ ∈ E z, (X z ρ : ℝ) := by
    intro z hz
    have hzc : z ∈ G.neighborFinset c := hZg hz
    have hsum : ∑ ρ ∈ E z, (X z ρ : ℝ)
        = ∑ c' ∈ G.neighborFinset z ∩ C, ((Ω.filter (fun ρ => piv G ρ c = z ∧ piv G ρ c' = z)).card : ℝ) := by
      simp only [X, E]
      rw [show (∑ ρ ∈ Ω.filter (fun ρ => piv G ρ c = z),
          (((G.neighborFinset z ∩ C).filter (fun c' => piv G ρ c' = z)).card : ℝ))
          = ∑ ρ ∈ Ω.filter (fun ρ => piv G ρ c = z), ∑ c' ∈ G.neighborFinset z ∩ C,
              (if piv G ρ c' = z then (1 : ℝ) else 0) by
        apply Finset.sum_congr rfl; intro ρ _; rw [Finset.card_filter]; push_cast; rfl]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c' _
      rw [Finset.sum_boole]
      congr 1
      rw [Finset.filter_filter]
    rw [hsum]
    have hterm : ∀ c' ∈ G.neighborFinset z ∩ C,
        β * (E z).card ≤ ((Ω.filter (fun ρ => piv G ρ c = z ∧ piv G ρ c' = z)).card : ℝ) := by
      intro c' hc'
      have hzc' : z ∈ G.neighborFinset c' := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hc'
        rw [SimpleGraph.mem_neighborFinset]; exact hc'.1.symm
      have hset : Ω.filter (fun ρ => piv G ρ c = z ∧ piv G ρ c' = z)
          = Ω.filter (fun ρ => IsFirst ρ (G.neighborFinset c ∪ G.neighborFinset c') z) := by
        ext ρ; simp only [mem_filter]
        rw [piv_eq_iff G ρ hzc, piv_eq_iff G ρ hzc', isFirst_union_iff hzc hzc']
      rw [hset]
      have hU : ((G.neighborFinset c ∪ G.neighborFinset c').card : ℝ) ≤ dc + Δ := by
        have h1 := Finset.card_union_le (G.neighborFinset c) (G.neighborFinset c')
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at h1
        have h2 : ((G.neighborFinset c ∪ G.neighborFinset c').card : ℝ) ≤ (G.degree c : ℝ) + G.degree c' := by
          exact_mod_cast h1
        linarith [hdeg c']
      have hUpos : (0 : ℝ) < ((G.neighborFinset c ∪ G.neighborFinset c').card : ℝ) := by
        have : 0 < (G.neighborFinset c ∪ G.neighborFinset c').card :=
          Finset.card_pos.2 ⟨z, mem_union_left _ hzc⟩
        exact_mod_cast this
      have hE := hEcard z hz
      have hc2 : ((Ω.filter (fun ρ => IsFirst ρ (G.neighborFinset c ∪ G.neighborFinset c') z)).card : ℝ)
          * ((G.neighborFinset c ∪ G.neighborFinset c').card : ℝ) = NF := by
        rw [hNF]
        have h := card_isFirst_mul (V := V) (mem_union_left (G.neighborFinset c') hzc)
        exact_mod_cast h
      -- β |E| = NF/(dc+Δ) ≤ NF/|U| = count
      have h1 : β * (E z).card = NF / (dc + Δ) := by
        rw [hβ]; field_simp; linarith
      have h2 : NF / (dc + Δ) ≤ NF / ((G.neighborFinset c ∪ G.neighborFinset c').card : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hUpos hU
      rw [h1]
      calc NF / (dc + Δ) ≤ NF / ((G.neighborFinset c ∪ G.neighborFinset c').card : ℝ) := h2
        _ = _ := by rw [← hc2]; field_simp
    calc β * ((G.neighborFinset z ∩ C).card : ℝ) * (E z).card
        = ∑ c' ∈ G.neighborFinset z ∩ C, β * (E z).card := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  -- good events
  let Gd : V → Finset (V ≃ Fin (Fintype.card V)) := fun z =>
    (E z).filter (fun ρ => β * ((G.neighborFinset z ∩ C).card : ℝ) / 2 ≤ (X z ρ : ℝ))
  have hGd : ∀ z ∈ Zg, β / 2 * (E z).card ≤ ((Gd z).card : ℝ) := by
    intro z hz
    set M := ((G.neighborFinset z ∩ C).card : ℝ) with hM
    have hM0 : 0 < M := by have h1 := hgood z hz; linarith
    have hXle : ∀ ρ, (X z ρ : ℝ) ≤ M := by
      intro ρ; rw [hM]; exact_mod_cast Finset.card_filter_le _ _
    have hpt : ∀ ρ ∈ E z, (X z ρ : ℝ) ≤ β * M / 2 + M * (if β * M / 2 ≤ (X z ρ : ℝ) then 1 else 0) := by
      intro ρ _
      split_ifs with h
      · have := hXle ρ; nlinarith [hβ0, hM0]
      · push Not at h; linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_boole] at hsum
    have hf := hfirst z hz
    have hcnt : ((E z).filter (fun ρ => β * M / 2 ≤ (X z ρ : ℝ))).card = (Gd z).card := rfl
    rw [hcnt] at hsum
    have : M * (β / 2 * (E z).card) ≤ M * (Gd z).card := by nlinarith
    exact le_of_mul_le_mul_left this hM0
  -- union of the good events lies in the capture event
  have hsub : Zg.biUnion Gd ⊆ univ.filter (fun ρ : V ≃ Fin (Fintype.card V) =>
      β * M₀ / 2 ≤ (blockMeet G ρ v c : ℝ)) := by
    intro ρ hρ
    rw [Finset.mem_biUnion] at hρ
    obtain ⟨z, hz, hρz⟩ := hρ
    simp only [Gd, E, mem_filter] at hρz
    obtain ⟨⟨_, hpz⟩, hX⟩ := hρz
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have h1 : β * M₀ / 2 ≤ β * ((G.neighborFinset z ∩ C).card : ℝ) / 2 := by
      have := hgood z hz; nlinarith
    have h2 : (X z ρ : ℝ) ≤ (blockMeet G ρ v c : ℝ) := by
      simp only [X, blockMeet]
      rw [hpz]
      exact_mod_cast Finset.card_le_card (fun c' hc' => by
        rw [mem_filter] at hc' ⊢
        exact ⟨hC (Finset.mem_inter.1 hc'.1).2, hc'.2⟩)
    linarith
  have hdisj : (Zg : Set V).PairwiseDisjoint Gd := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro ρ ha hb
    simp only [Gd, E, mem_filter] at ha hb
    exact hab (ha.1.2.symm.trans hb.1.2)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hcard
  have hcardR : (∑ z ∈ Zg, ((Gd z).card : ℝ)) ≤
      ((univ.filter (fun ρ : V ≃ Fin (Fintype.card V) =>
        β * M₀ / 2 ≤ (blockMeet G ρ v c : ℝ))).card : ℝ) := by exact_mod_cast hcard
  have hlow : ∑ z ∈ Zg, β / 2 * (NF / dc) ≤ ∑ z ∈ Zg, ((Gd z).card : ℝ) := by
    apply Finset.sum_le_sum; intro z hz
    have h1 := hGd z hz
    have h2 := hEcard z hz
    have : ((E z).card : ℝ) = NF / dc := by rw [← h2]; field_simp
    rw [this] at h1; exact h1
  rw [Finset.sum_const, nsmul_eq_mul] at hlow
  have e : β * (Zg.card : ℝ) / (2 * dc) * NF = (Zg.card : ℝ) * (β / 2 * (NF / dc)) := by
    field_simp
  rw [e]
  linarith

end Pivot
end MinHash
end OMA.Erdos1013Opus

namespace OMA.Erdos1013Opus
open Finset

section KeyLemma
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- neighbours of v never captured (in any of the r rounds) at threshold Z -/
noncomputable def NCset {r : ℕ} (ρs : Fin r → (V ≃ Fin (Fintype.card V))) (v : V) (Z : ℝ) : Finset V :=
  (G.neighborFinset v).filter (fun w => ∀ i, (blockMeet G (ρs i) v w : ℝ) < Z)

/-- near-twins of x -/
noncomputable def Ycl (x : V) (T₁ : ℝ) : Finset V :=
  univ.filter (fun y => y ≠ x ∧ T₁ ≤ (((G.neighborFinset x) ∩ G.neighborFinset y).card : ℝ))

lemma card_Ycl (x : V) (T₁ Δ : ℝ) (hT₁ : 0 < T₁) (hdeg : ∀ u, (G.degree u : ℝ) ≤ Δ) :
    ((Ycl G x T₁).card : ℝ) ≤ Δ ^ 2 / T₁ := by
  have hΔ0 : 0 ≤ Δ := le_trans (Nat.cast_nonneg _) (hdeg x)
  rw [le_div_iff₀ hT₁]
  have h1 : ((Ycl G x T₁).card : ℝ) * T₁ ≤ ∑ y ∈ Ycl G x T₁,
      (((G.neighborFinset x) ∩ G.neighborFinset y).card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum; intro y hy
    exact (Finset.mem_filter.1 hy).2.2
  have h2 : ∑ y ∈ Ycl G x T₁, (((G.neighborFinset x) ∩ G.neighborFinset y).card : ℝ)
      ≤ ∑ y, (((G.neighborFinset x) ∩ G.neighborFinset y).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  have h3 : ∑ y, (((G.neighborFinset x) ∩ G.neighborFinset y).card : ℝ) ≤ Δ ^ 2 := by
    rw [sum_codeg]
    calc ∑ w ∈ G.neighborFinset x, (G.degree w : ℝ) ≤ ∑ w ∈ G.neighborFinset x, Δ :=
          Finset.sum_le_sum (fun w _ => hdeg w)
      _ = (G.degree x : ℝ) * Δ := by
          rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ Δ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (hdeg x) hΔ0
  linarith


/-- r independent rounds: a vertex that is captured with probability >= q in one round escapes all
r rounds with probability <= (1-q)^r. -/
lemma never_captured_count (v c : V) (C : Finset V) (hC : C ⊆ G.neighborFinset v) (Δ : ℝ)
    (hdeg : ∀ u, (G.degree u : ℝ) ≤ Δ) (Zg : Finset V) (hZg : Zg ⊆ G.neighborFinset c)
    (M₀ : ℝ) (hM₀ : 0 < M₀) (hgood : ∀ z ∈ Zg, M₀ ≤ ((G.neighborFinset z ∩ C).card : ℝ))
    (hdc : 0 < G.degree c) (Z q : ℝ)
    (hZ : Z ≤ ((G.degree c : ℝ) / (G.degree c + Δ)) * M₀ / 2)
    (hq : q ≤ ((G.degree c : ℝ) / (G.degree c + Δ)) * (Zg.card : ℝ) / (2 * G.degree c))
    (r : ℕ) :
    (((univ : Finset (Fin r → (V ≃ Fin (Fintype.card V)))).filter
        (fun ρs => ∀ i, (blockMeet G (ρs i) v c : ℝ) < Z)).card : ℝ)
      ≤ ((1 - q) * (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ)) ^ r := by
  set Ω := (univ : Finset (V ≃ Fin (Fintype.card V)))
  set F := Ω.filter (fun ρ => (blockMeet G ρ v c : ℝ) < Z)
  have hpi : ((univ : Finset (Fin r → (V ≃ Fin (Fintype.card V)))).filter
        (fun ρs => ∀ i, (blockMeet G (ρs i) v c : ℝ) < Z)) = Fintype.piFinset (fun _ => F) := by
    ext ρs; simp [F, Fintype.mem_piFinset, Ω]
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  have hcap := capture_count G v c C hC Δ hdeg Zg hZg M₀ hM₀ hgood hdc
  have hsub : Ω.filter (fun ρ => ((G.degree c : ℝ) / (G.degree c + Δ)) * M₀ / 2
      ≤ (blockMeet G ρ v c : ℝ)) ⊆ Ω.filter (fun ρ => ¬ ((blockMeet G ρ v c : ℝ) < Z)) := by
    intro ρ hρ
    rw [mem_filter] at hρ ⊢
    exact ⟨hρ.1, by push Not; linarith [hρ.2]⟩
  have hc1 := Finset.card_le_card hsub
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Ω) (p := fun ρ => (blockMeet G ρ v c : ℝ) < Z)
  have hΩ : (Ω.card : ℝ) = (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) := by
    rw [Finset.card_univ]
  have hsplitR : (F.card : ℝ) + ((Ω.filter (fun ρ => ¬ ((blockMeet G ρ v c : ℝ) < Z))).card : ℝ)
      = (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) := by
    rw [← hΩ]; exact_mod_cast hsplit
  have hc1R : ((Ω.filter (fun ρ => ((G.degree c : ℝ) / (G.degree c + Δ)) * M₀ / 2
      ≤ (blockMeet G ρ v c : ℝ))).card : ℝ)
      ≤ ((Ω.filter (fun ρ => ¬ ((blockMeet G ρ v c : ℝ) < Z))).card : ℝ) := by exact_mod_cast hc1
  have hNF0 : (0 : ℝ) ≤ (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) := Nat.cast_nonneg _
  have : q * (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ)
      ≤ ((G.degree c : ℝ) / (G.degree c + Δ)) * (Zg.card : ℝ) / (2 * G.degree c)
        * (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) := mul_le_mul_of_nonneg_right hq hNF0
  nlinarith


/-- vertices of N(x) with many near-twin neighbours -/
noncomputable def HighS (x : V) (T₁ T₂ : ℝ) : Finset V :=
  (G.neighborFinset x).filter (fun c => T₂ ≤ ((G.neighborFinset c ∩ Ycl G x T₁).card : ℝ))

noncomputable def LowS (x : V) (T₁ T₂ : ℝ) : Finset V :=
  (G.neighborFinset x).filter (fun c => ¬ T₂ ≤ ((G.neighborFinset c ∩ Ycl G x T₁).card : ℝ))

/-- good pivots of c for the chunk N(x) ∩ N(v) -/
noncomputable def goodS (x v c : V) (T₁ M₀ : ℝ) : Finset V :=
  (G.neighborFinset c ∩ Ycl G x T₁).filter
    (fun z => M₀ ≤ ((G.neighborFinset z ∩ (G.neighborFinset x ∩ G.neighborFinset v)).card : ℝ))

noncomputable def BadS (x v : V) (T₁ T₂ M₀ : ℝ) : Finset V :=
  ((G.neighborFinset x ∩ G.neighborFinset v) ∩ HighS G x T₁ T₂).filter
    (fun c => ¬ T₂ / 2 ≤ ((goodS G x v c T₁ M₀).card : ℝ))

/-- few high vertices of a chunk lack good pivots -/
lemma card_BadS (x v : V) (T₁ T₂ M₀ : ℝ) (hT₂ : 0 < T₂) (hM : 0 ≤ M₀) :
    ((BadS G x v T₁ T₂ M₀).card : ℝ) ≤ 2 * ((Ycl G x T₁).card : ℝ) * M₀ / T₂ := by
  set Cv := G.neighborFinset x ∩ G.neighborFinset v
  set Y := Ycl G x T₁
  set P : V → Prop := fun z => ¬ M₀ ≤ ((G.neighborFinset z ∩ Cv).card : ℝ)
  -- each bad c has > T₂/2 bad pivots
  have hper : ∀ c ∈ BadS G x v T₁ T₂ M₀,
      T₂ / 2 ≤ (((G.neighborFinset c ∩ Y).filter P).card : ℝ) := by
    intro c hc
    simp only [BadS, mem_filter, mem_inter] at hc
    obtain ⟨⟨_, hH⟩, hg⟩ := hc
    simp only [HighS, mem_filter] at hH
    have hsplit := Finset.card_filter_add_card_filter_not (s := G.neighborFinset c ∩ Y)
      (p := fun z => M₀ ≤ ((G.neighborFinset z ∩ Cv).card : ℝ))
    have hgood_eq : ((G.neighborFinset c ∩ Y).filter
        (fun z => M₀ ≤ ((G.neighborFinset z ∩ Cv).card : ℝ))) = goodS G x v c T₁ M₀ := rfl
    rw [hgood_eq] at hsplit
    have h1 : (((goodS G x v c T₁ M₀).card : ℝ)) + (((G.neighborFinset c ∩ Y).filter P).card : ℝ)
        = ((G.neighborFinset c ∩ Y).card : ℝ) := by exact_mod_cast hsplit
    push Not at hg
    linarith [hH.2]
  -- double counting
  have hdc : ∑ c ∈ Cv, ((((G.neighborFinset c ∩ Y).filter P).card : ℕ) : ℝ)
      = ∑ z ∈ Y.filter P, (((G.neighborFinset z ∩ Cv).card : ℕ) : ℝ) := by
    have e1 : ∀ c, (((G.neighborFinset c ∩ Y).filter P).card : ℝ)
        = ∑ z ∈ Y.filter P, (if G.Adj c z then (1 : ℝ) else 0) := by
      intro c
      rw [Finset.sum_boole]; congr 1; congr 1
      ext z; simp only [mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]; tauto
    have e2 : ∀ z, (((G.neighborFinset z ∩ Cv).card : ℕ) : ℝ)
        = ∑ c ∈ Cv, (if G.Adj c z then (1 : ℝ) else 0) := by
      intro z
      rw [Finset.sum_boole]; congr 1; congr 1
      ext c; simp only [mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
    simp only [e1, e2]
    exact Finset.sum_comm
  have hbad_sub : BadS G x v T₁ T₂ M₀ ⊆ Cv := by
    intro c hc; simp only [BadS, mem_filter, mem_inter] at hc; exact mem_inter.2 hc.1.1
  have h1 : ((BadS G x v T₁ T₂ M₀).card : ℝ) * (T₂ / 2)
      ≤ ∑ c ∈ Cv, ((((G.neighborFinset c ∩ Y).filter P).card : ℕ) : ℝ) := by
    calc ((BadS G x v T₁ T₂ M₀).card : ℝ) * (T₂ / 2)
        = ∑ c ∈ BadS G x v T₁ T₂ M₀, T₂ / 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ BadS G x v T₁ T₂ M₀, ((((G.neighborFinset c ∩ Y).filter P).card : ℕ) : ℝ) :=
          Finset.sum_le_sum hper
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hbad_sub (fun _ _ _ => Nat.cast_nonneg _)
  have h2 : ∑ z ∈ Y.filter P, (((G.neighborFinset z ∩ Cv).card : ℕ) : ℝ) ≤ (Y.card : ℝ) * M₀ := by
    calc ∑ z ∈ Y.filter P, (((G.neighborFinset z ∩ Cv).card : ℕ) : ℝ)
        ≤ ∑ z ∈ Y.filter P, M₀ := by
          apply Finset.sum_le_sum; intro z hz
          have := (mem_filter.1 hz).2; simp only [P] at this; push Not at this; exact this.le
      _ = ((Y.filter P).card : ℝ) * M₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Y.card : ℝ) * M₀ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hM
  rw [hdc] at h1
  rw [le_div_iff₀ hT₂]
  linarith


/-- LEMMA H: low vertices (few near-twin neighbours) carry little 4-cycle mass -/
lemma lemmaH (x : V) (T₁ T₂ Δ : ℝ) (hT₂ : 0 ≤ T₂) (hdeg : ∀ u, (G.degree u : ℝ) ≤ Δ) :
    ∑ v ∈ Ycl G x T₁, (((G.neighborFinset x ∩ G.neighborFinset v).card : ℝ) *
        (((G.neighborFinset x ∩ G.neighborFinset v) ∩ LowS G x T₁ T₂).card : ℝ)) ≤ T₂ * Δ ^ 2 := by
  have hΔ0 : 0 ≤ Δ := le_trans (Nat.cast_nonneg _) (hdeg x)
  have hCv : ∀ v, (((G.neighborFinset x ∩ G.neighborFinset v).card : ℝ)) ≤ Δ := by
    intro v
    have : (G.neighborFinset x ∩ G.neighborFinset v).card ≤ G.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card inter_subset_left
    calc ((G.neighborFinset x ∩ G.neighborFinset v).card : ℝ) ≤ (G.degree x : ℝ) := by exact_mod_cast this
      _ ≤ Δ := hdeg x
  have h1 : ∑ v ∈ Ycl G x T₁, (((G.neighborFinset x ∩ G.neighborFinset v).card : ℝ) *
        (((G.neighborFinset x ∩ G.neighborFinset v) ∩ LowS G x T₁ T₂).card : ℝ))
      ≤ Δ * ∑ v ∈ Ycl G x T₁, (((G.neighborFinset x ∩ G.neighborFinset v) ∩ LowS G x T₁ T₂).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_right (hCv v) (Nat.cast_nonneg _))
  have hdc : ∑ v ∈ Ycl G x T₁, (((G.neighborFinset x ∩ G.neighborFinset v) ∩ LowS G x T₁ T₂).card : ℝ)
      = ∑ c ∈ LowS G x T₁ T₂, ((G.neighborFinset c ∩ Ycl G x T₁).card : ℝ) := by
    have e1 : ∀ v, (((G.neighborFinset x ∩ G.neighborFinset v) ∩ LowS G x T₁ T₂).card : ℝ)
        = ∑ c ∈ LowS G x T₁ T₂, (if G.Adj v c then (1 : ℝ) else 0) := by
      intro v; rw [Finset.sum_boole]; congr 1; congr 1
      ext c; simp only [LowS, mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]; tauto
    have e2 : ∀ c, ((G.neighborFinset c ∩ Ycl G x T₁).card : ℝ)
        = ∑ v ∈ Ycl G x T₁, (if G.Adj v c then (1 : ℝ) else 0) := by
      intro c; rw [Finset.sum_boole]; congr 1; congr 1
      ext v; simp only [mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
    simp only [e1, e2]; exact Finset.sum_comm
  have h2 : ∑ c ∈ LowS G x T₁ T₂, ((G.neighborFinset c ∩ Ycl G x T₁).card : ℝ) ≤ T₂ * Δ := by
    calc ∑ c ∈ LowS G x T₁ T₂, ((G.neighborFinset c ∩ Ycl G x T₁).card : ℝ)
        ≤ ∑ c ∈ LowS G x T₁ T₂, T₂ := by
          apply Finset.sum_le_sum; intro c hc
          have := (mem_filter.1 hc).2; push Not at this; exact this.le
      _ = ((LowS G x T₁ T₂).card : ℝ) * T₂ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Δ * T₂ := by
          apply mul_le_mul_of_nonneg_right _ hT₂
          have : (LowS G x T₁ T₂).card ≤ G.degree x := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_filter_le _ _
          calc ((LowS G x T₁ T₂).card : ℝ) ≤ (G.degree x : ℝ) := by exact_mod_cast this
            _ ≤ Δ := hdeg x
      _ = T₂ * Δ := by ring
  rw [hdc] at h1
  calc _ ≤ Δ * ∑ c ∈ LowS G x T₁ T₂, ((G.neighborFinset c ∩ Ycl G x T₁).card : ℝ) := h1
    _ ≤ Δ * (T₂ * Δ) := mul_le_mul_of_nonneg_left h2 hΔ0
    _ = T₂ * Δ ^ 2 := by ring


set_option maxHeartbeats 2000000 in
/-- KEY LEMMA (finite form). For every vertex x, summed over all r-tuples of random orders,
  Σ_v |N(x) ∩ NC_v|^2 ≤ |Ω|^r (Δ² + T₁Δ² + T₂Δ² + (1-q₀)^r Δ³ + 2Δ⁵M₀/(T₁²T₂)),
with capture threshold Z = β₀ M₀/2, q₀ = β₀ (T₂/2)/(2Δ), β₀ = T₂/(T₂+Δ). -/
theorem key_lemma (x : V) (Δ T₁ T₂ M₀ : ℝ) (hΔ : 0 < Δ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hT₂Δ : T₂ ≤ Δ) (hM₀ : 0 < M₀) (hdeg : ∀ u, (G.degree u : ℝ) ≤ Δ) (r : ℕ) :
    ∑ ρs : Fin r → (V ≃ Fin (Fintype.card V)), ∑ v,
        (((G.neighborFinset x ∩ NCset G ρs v (T₂ / (T₂ + Δ) * M₀ / 2)).card : ℝ)) ^ 2
      ≤ (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) ^ r *
        (Δ ^ 2 + T₁ * Δ ^ 2 + T₂ * Δ ^ 2 + (1 - T₂ / (T₂ + Δ) * (T₂ / 2) / (2 * Δ)) ^ r * Δ ^ 3
          + 2 * Δ ^ 5 * M₀ / (T₁ ^ 2 * T₂)) := by
  set Z := T₂ / (T₂ + Δ) * M₀ / 2 with hZ
  set q₀ := T₂ / (T₂ + Δ) * (T₂ / 2) / (2 * Δ) with hq₀
  set NF := (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) with hNF
  set Y := Ycl G x T₁ with hY
  set Cv : V → Finset V := fun v => G.neighborFinset x ∩ G.neighborFinset v with hCvdef
  have hβ0 : 0 < T₂ / (T₂ + Δ) := div_pos hT₂ (by linarith)
  have hβ1 : T₂ / (T₂ + Δ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hq0 : 0 ≤ q₀ := by rw [hq₀]; positivity
  have hq1 : q₀ ≤ 1 := by
    rw [hq₀]
    have h1 : T₂ / 2 / (2 * Δ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc T₂ / (T₂ + Δ) * (T₂ / 2) / (2 * Δ) = T₂ / (T₂ + Δ) * (T₂ / 2 / (2 * Δ)) := by ring
      _ ≤ 1 * 1 := mul_le_mul hβ1 h1 (by positivity) (by norm_num)
      _ = 1 := by ring
  have hNF0 : 0 ≤ NF := Nat.cast_nonneg _
  have hCvΔ : ∀ v, ((Cv v).card : ℝ) ≤ Δ := by
    intro v
    have : (Cv v).card ≤ G.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card inter_subset_left
    calc ((Cv v).card : ℝ) ≤ (G.degree x : ℝ) := by exact_mod_cast this
      _ ≤ Δ := hdeg x
  have hsumCv : ∑ v, ((Cv v).card : ℝ) ≤ Δ ^ 2 := by
    simp only [hCvdef]
    rw [sum_codeg]
    calc ∑ w ∈ G.neighborFinset x, (G.degree w : ℝ) ≤ ∑ w ∈ G.neighborFinset x, Δ :=
          Finset.sum_le_sum (fun w _ => hdeg w)
      _ = (G.degree x : ℝ) * Δ := by
          rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ Δ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (hdeg x) hΔ.le
  -- pointwise bound
  let H : V → Finset V := fun _ => HighS G x T₁ T₂
  let g : (Fin r → (V ≃ Fin (Fintype.card V))) → V → ℝ := fun ρs v =>
    (if v = x then Δ ^ 2 else 0) + (if v ∉ Y ∧ v ≠ x then T₁ * ((Cv v).card : ℝ) else 0)
      + (if v ∈ Y then ((Cv v).card : ℝ) * ((((Cv v) ∩ LowS G x T₁ T₂).card : ℝ)
          + ((((Cv v) ∩ HighS G x T₁ T₂).filter (fun c => ∀ i, (blockMeet G (ρs i) v c : ℝ) < Z)).card : ℝ))
        else 0)
  have hpt : ∀ ρs v, (((G.neighborFinset x ∩ NCset G ρs v Z).card : ℝ)) ^ 2 ≤ g ρs v := by
    intro ρs v
    have hsubC : G.neighborFinset x ∩ NCset G ρs v Z ⊆ Cv v := by
      intro w hw; rw [mem_inter] at hw ⊢
      exact ⟨hw.1, (mem_filter.1 hw.2).1⟩
    have hle : (((G.neighborFinset x ∩ NCset G ρs v Z).card : ℝ)) ≤ ((Cv v).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubC
    have h0 : (0 : ℝ) ≤ ((G.neighborFinset x ∩ NCset G ρs v Z).card : ℝ) := Nat.cast_nonneg _
    by_cases hvx : v = x
    · have hY' : v ∉ Y := by
        rw [hY]; simp [Ycl, hvx]
      simp only [g, hvx, if_true, hY']
      have : (((G.neighborFinset x ∩ NCset G ρs x Z).card : ℝ)) ≤ Δ := by
        rw [hvx] at hle; exact le_trans hle (hCvΔ x)
      have hx0 : (0:ℝ) ≤ ((G.neighborFinset x ∩ NCset G ρs x Z).card : ℝ) := Nat.cast_nonneg _
      rw [hvx] at h0
      simp only [ne_eq, not_true_eq_false, and_false, if_false, add_zero]
      by_cases hxY : x ∈ Y
      · exfalso; rw [hY] at hxY; simp [Ycl] at hxY
      · simp only [hxY, if_false, add_zero]; nlinarith
    · by_cases hvY : v ∈ Y
      · simp only [g, hvx, if_false, hvY, if_true, zero_add]
        simp only [not_true_eq_false, false_and, if_false, zero_add]
        have hsplit : G.neighborFinset x ∩ NCset G ρs v Z ⊆
            ((Cv v) ∩ LowS G x T₁ T₂) ∪
              (((Cv v) ∩ HighS G x T₁ T₂).filter (fun c => ∀ i, (blockMeet G (ρs i) v c : ℝ) < Z)) := by
          intro w hw
          have hwC := hsubC hw
          rw [mem_inter] at hw
          have hwNC := mem_filter.1 hw.2
          by_cases hH : T₂ ≤ ((G.neighborFinset w ∩ Ycl G x T₁).card : ℝ)
          · apply mem_union_right
            rw [mem_filter, mem_inter]
            exact ⟨⟨hwC, mem_filter.2 ⟨hw.1, hH⟩⟩, hwNC.2⟩
          · apply mem_union_left
            rw [mem_inter]
            exact ⟨hwC, mem_filter.2 ⟨hw.1, hH⟩⟩
        have hcs := Finset.card_le_card hsplit
        have hcu := Finset.card_union_le ((Cv v) ∩ LowS G x T₁ T₂)
          (((Cv v) ∩ HighS G x T₁ T₂).filter (fun c => ∀ i, (blockMeet G (ρs i) v c : ℝ) < Z))
        have hsum : (((G.neighborFinset x ∩ NCset G ρs v Z).card : ℝ)) ≤
            ((((Cv v) ∩ LowS G x T₁ T₂).card : ℝ)
              + ((((Cv v) ∩ HighS G x T₁ T₂).filter (fun c => ∀ i, (blockMeet G (ρs i) v c : ℝ) < Z)).card : ℝ)) := by
          exact_mod_cast le_trans hcs hcu
        rw [sq]
        exact mul_le_mul hle hsum h0 (Nat.cast_nonneg _)
      · simp only [g, hvx, if_false, hvY, zero_add, add_zero]
        rw [if_pos (by simp [hvx, hvY])]
        have hCvT : ((Cv v).card : ℝ) < T₁ := by
          by_contra hc; push Not at hc
          apply hvY; rw [hY]; simp only [Ycl, mem_filter, mem_univ, true_and]; exact ⟨hvx, hc⟩
        rw [sq]
        calc ((G.neighborFinset x ∩ NCset G ρs v Z).card : ℝ) * ((G.neighborFinset x ∩ NCset G ρs v Z).card : ℝ)
            ≤ ((Cv v).card : ℝ) * ((Cv v).card : ℝ) := mul_le_mul hle hle h0 (Nat.cast_nonneg _)
          _ ≤ T₁ * ((Cv v).card : ℝ) := mul_le_mul_of_nonneg_right hCvT.le (Nat.cast_nonneg _)
  -- per-c count of escaping orders
  have hcount : ∀ v ∈ Y, ∀ c ∈ (Cv v) ∩ HighS G x T₁ T₂,
      (((univ : Finset (Fin r → (V ≃ Fin (Fintype.card V)))).filter
        (fun ρs => ∀ i, (blockMeet G (ρs i) v c : ℝ) < Z)).card : ℝ)
        ≤ (1 - q₀) ^ r * NF ^ r + (if c ∈ BadS G x v T₁ T₂ M₀ then NF ^ r else 0) := by
    intro v _ c hc
    by_cases hb : c ∈ BadS G x v T₁ T₂ M₀
    · rw [if_pos hb]
      have : (((univ : Finset (Fin r → (V ≃ Fin (Fintype.card V)))).filter
          (fun ρs => ∀ i, (blockMeet G (ρs i) v c : ℝ) < Z)).card : ℝ) ≤ NF ^ r := by
        have h1 := Finset.card_filter_le (univ : Finset (Fin r → (V ≃ Fin (Fintype.card V))))
          (fun ρs => ∀ i, (blockMeet G (ρs i) v c : ℝ) < Z)
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
        rw [hNF]; exact_mod_cast h1
      have h2 : 0 ≤ (1 - q₀) ^ r * NF ^ r := by
        apply mul_nonneg (pow_nonneg (by linarith) r) (pow_nonneg hNF0 r)
      linarith
    · rw [if_neg hb, add_zero]
      have hcH : c ∈ HighS G x T₁ T₂ := (mem_inter.1 hc).2
      have hcC : c ∈ Cv v := (mem_inter.1 hc).1
      have hHigh := (mem_filter.1 hcH).2
      have hgoodcard : T₂ / 2 ≤ ((goodS G x v c T₁ M₀).card : ℝ) := by
        by_contra hcon
        exact hb (mem_filter.2 ⟨hc, hcon⟩)
      have hdegc : T₂ ≤ (G.degree c : ℝ) := by
        have : (G.neighborFinset c ∩ Ycl G x T₁).card ≤ G.degree c := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card inter_subset_left
        calc T₂ ≤ ((G.neighborFinset c ∩ Ycl G x T₁).card : ℝ) := hHigh
          _ ≤ (G.degree c : ℝ) := by exact_mod_cast this
      have hdc : 0 < G.degree c := by
        have : (0 : ℝ) < G.degree c := by linarith
        exact_mod_cast this
      have hβc : T₂ / (T₂ + Δ) ≤ (G.degree c : ℝ) / (G.degree c + Δ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      have hZc : Z ≤ (G.degree c : ℝ) / (G.degree c + Δ) * M₀ / 2 := by
        rw [hZ]; nlinarith
      have hqc : q₀ ≤ (G.degree c : ℝ) / (G.degree c + Δ) * ((goodS G x v c T₁ M₀).card : ℝ)
          / (2 * G.degree c) := by
        rw [hq₀]
        have hdc0 : (0 : ℝ) < G.degree c := by linarith
        have hdcΔ : (G.degree c : ℝ) ≤ Δ := hdeg c
        have e1 : T₂ / (T₂ + Δ) * (T₂ / 2) / (2 * Δ) ≤ T₂ / (T₂ + Δ) * (T₂ / 2) / (2 * G.degree c) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        have e2 : T₂ / (T₂ + Δ) * (T₂ / 2) / (2 * G.degree c)
            ≤ (G.degree c : ℝ) / (G.degree c + Δ) * ((goodS G x v c T₁ M₀).card : ℝ) / (2 * G.degree c) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul hβc hgoodcard (by positivity) (by positivity)
        linarith
      have hZg : goodS G x v c T₁ M₀ ⊆ G.neighborFinset c := by
        intro z hz; exact (mem_inter.1 (mem_filter.1 hz).1).1
      have hgood : ∀ z ∈ goodS G x v c T₁ M₀, M₀ ≤ ((G.neighborFinset z ∩ Cv v).card : ℝ) := by
        intro z hz; exact (mem_filter.1 hz).2
      have hCsub : Cv v ⊆ G.neighborFinset v := inter_subset_right
      have := never_captured_count G v c (Cv v) hCsub Δ hdeg (goodS G x v c T₁ M₀) hZg M₀ hM₀
        hgood hdc Z q₀ hZc hqc r
      rw [mul_pow] at this
      exact this
  -- summation
  set Ω := (univ : Finset (Fin r → (V ≃ Fin (Fintype.card V))))
  have hΩcard : (Ω.card : ℝ) = NF ^ r := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hNF]; push_cast; rfl
  set filt : (Fin r → (V ≃ Fin (Fintype.card V))) → V → ℝ := fun ρs v =>
    ((((Cv v) ∩ HighS G x T₁ T₂).filter (fun c => ∀ i, (blockMeet G (ρs i) v c : ℝ) < Z)).card : ℝ)
  set A := ∑ v, (if v ∉ Y ∧ v ≠ x then T₁ * ((Cv v).card : ℝ) else 0)
  have hA : A ≤ T₁ * Δ ^ 2 := by
    calc A ≤ ∑ v, T₁ * ((Cv v).card : ℝ) := by
          apply Finset.sum_le_sum; intro v _
          split_ifs
          · exact le_refl _
          · exact mul_nonneg hT₁.le (Nat.cast_nonneg _)
      _ = T₁ * ∑ v, ((Cv v).card : ℝ) := by rw [Finset.mul_sum]
      _ ≤ T₁ * Δ ^ 2 := mul_le_mul_of_nonneg_left hsumCv hT₁.le
  have hgsum : ∀ ρs, ∑ v, g ρs v = Δ ^ 2 + A
      + ∑ v ∈ Y, ((Cv v).card : ℝ) * ((((Cv v) ∩ LowS G x T₁ T₂).card : ℝ) + filt ρs v) := by
    intro ρs
    simp only [g, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' univ x (fun _ => Δ ^ 2), if_pos (mem_univ x)]
    congr 1
    rw [← Finset.sum_filter]
    congr 1
    ext v; simp
  have hL := lemmaH G x T₁ T₂ Δ hT₂.le hdeg
  have hfilt : ∀ v ∈ Y, ∑ ρs ∈ Ω, filt ρs v
      ≤ ((Cv v).card : ℝ) * ((1 - q₀) ^ r * NF ^ r)
        + ((BadS G x v T₁ T₂ M₀).card : ℝ) * NF ^ r := by
    intro v hv
    have hswap : ∑ ρs ∈ Ω, filt ρs v = ∑ c ∈ (Cv v) ∩ HighS G x T₁ T₂,
        ((Ω.filter (fun ρs => ∀ i, (blockMeet G (ρs i) v c : ℝ) < Z)).card : ℝ) := by
      simp only [filt]
      have e1 : ∀ ρs : Fin r → (V ≃ Fin (Fintype.card V)), ((((Cv v) ∩ HighS G x T₁ T₂).filter
          (fun c => ∀ i, (blockMeet G (ρs i) v c : ℝ) < Z)).card : ℝ)
          = ∑ c ∈ (Cv v) ∩ HighS G x T₁ T₂, (if ∀ i, (blockMeet G (ρs i) v c : ℝ) < Z then (1 : ℝ) else 0) := by
        intro ρs; rw [Finset.sum_boole]
      simp only [e1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      rw [Finset.sum_boole]
    rw [hswap]
    calc ∑ c ∈ (Cv v) ∩ HighS G x T₁ T₂, ((Ω.filter (fun ρs => ∀ i, (blockMeet G (ρs i) v c : ℝ) < Z)).card : ℝ)
        ≤ ∑ c ∈ (Cv v) ∩ HighS G x T₁ T₂,
            ((1 - q₀) ^ r * NF ^ r + (if c ∈ BadS G x v T₁ T₂ M₀ then NF ^ r else 0)) :=
          Finset.sum_le_sum (fun c hc => hcount v hv c hc)
      _ = (((Cv v) ∩ HighS G x T₁ T₂).card : ℝ) * ((1 - q₀) ^ r * NF ^ r)
            + ((BadS G x v T₁ T₂ M₀).card : ℝ) * NF ^ r := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul]
          have hfe : ((Cv v) ∩ HighS G x T₁ T₂).filter (fun c => c ∈ BadS G x v T₁ T₂ M₀)
              = BadS G x v T₁ T₂ M₀ := by
            rw [Finset.filter_mem_eq_inter]
            apply Finset.inter_eq_right.2
            intro c hc; exact (mem_filter.1 hc).1
          rw [hfe]
      _ ≤ ((Cv v).card : ℝ) * ((1 - q₀) ^ r * NF ^ r)
            + ((BadS G x v T₁ T₂ M₀).card : ℝ) * NF ^ r := by
          have h1 : (((Cv v) ∩ HighS G x T₁ T₂).card : ℝ) ≤ ((Cv v).card : ℝ) := by
            exact_mod_cast Finset.card_le_card inter_subset_left
          have h2 : 0 ≤ (1 - q₀) ^ r * NF ^ r := mul_nonneg (pow_nonneg (by linarith) r) (pow_nonneg hNF0 r)
          nlinarith
  have hYcard := card_Ycl G x T₁ Δ hT₁ hdeg
  have hbad : ∀ v, ((BadS G x v T₁ T₂ M₀).card : ℝ) ≤ 2 * (Y.card : ℝ) * M₀ / T₂ :=
    fun v => card_BadS G x v T₁ T₂ M₀ hT₂ hM₀.le
  -- assemble
  have hstep1 : ∑ ρs ∈ Ω, ∑ v, (((G.neighborFinset x ∩ NCset G ρs v Z).card : ℝ)) ^ 2
      ≤ ∑ ρs ∈ Ω, ∑ v, g ρs v :=
    Finset.sum_le_sum (fun ρs _ => Finset.sum_le_sum (fun v _ => hpt ρs v))
  have hstep2 : ∑ ρs ∈ Ω, ∑ v, g ρs v = NF ^ r * (Δ ^ 2 + A
      + ∑ v ∈ Y, ((Cv v).card : ℝ) * (((Cv v) ∩ LowS G x T₁ T₂).card : ℝ))
      + ∑ v ∈ Y, ((Cv v).card : ℝ) * ∑ ρs ∈ Ω, filt ρs v := by
    simp only [hgsum, mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hΩcard]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    ring
  have hstep3 : ∑ v ∈ Y, ((Cv v).card : ℝ) * ∑ ρs ∈ Ω, filt ρs v
      ≤ ∑ v ∈ Y, (((Cv v).card : ℝ) ^ 2 * ((1 - q₀) ^ r * NF ^ r)
          + Δ * (2 * (Y.card : ℝ) * M₀ / T₂) * NF ^ r) := by
    apply Finset.sum_le_sum; intro v hv
    have h1 := hfilt v hv
    have hC0 : (0 : ℝ) ≤ ((Cv v).card : ℝ) := Nat.cast_nonneg _
    have hNFr : 0 ≤ NF ^ r := pow_nonneg hNF0 r
    calc ((Cv v).card : ℝ) * ∑ ρs ∈ Ω, filt ρs v
        ≤ ((Cv v).card : ℝ) * (((Cv v).card : ℝ) * ((1 - q₀) ^ r * NF ^ r)
            + ((BadS G x v T₁ T₂ M₀).card : ℝ) * NF ^ r) := mul_le_mul_of_nonneg_left h1 hC0
      _ ≤ ((Cv v).card : ℝ) ^ 2 * ((1 - q₀) ^ r * NF ^ r)
            + Δ * (2 * (Y.card : ℝ) * M₀ / T₂) * NF ^ r := by
          have hb := hbad v
          have hb0 : (0:ℝ) ≤ ((BadS G x v T₁ T₂ M₀).card : ℝ) := Nat.cast_nonneg _
          have hCΔ := hCvΔ v
          have : ((Cv v).card : ℝ) * ((BadS G x v T₁ T₂ M₀).card : ℝ) ≤ Δ * (2 * (Y.card : ℝ) * M₀ / T₂) :=
            mul_le_mul hCΔ hb hb0 hΔ.le
          nlinarith
  have hsq : ∑ v ∈ Y, ((Cv v).card : ℝ) ^ 2 ≤ Δ ^ 3 := by
    calc ∑ v ∈ Y, ((Cv v).card : ℝ) ^ 2 ≤ ∑ v, ((Cv v).card : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ v, Δ * ((Cv v).card : ℝ) := by
          apply Finset.sum_le_sum; intro v _
          rw [sq]; exact mul_le_mul_of_nonneg_right (hCvΔ v) (Nat.cast_nonneg _)
      _ = Δ * ∑ v, ((Cv v).card : ℝ) := by rw [Finset.mul_sum]
      _ ≤ Δ * Δ ^ 2 := mul_le_mul_of_nonneg_left hsumCv hΔ.le
      _ = Δ ^ 3 := by ring
  have hstep4 : ∑ v ∈ Y, (((Cv v).card : ℝ) ^ 2 * ((1 - q₀) ^ r * NF ^ r)
          + Δ * (2 * (Y.card : ℝ) * M₀ / T₂) * NF ^ r)
      ≤ NF ^ r * ((1 - q₀) ^ r * Δ ^ 3 + 2 * Δ ^ 5 * M₀ / (T₁ ^ 2 * T₂)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have hq' : 0 ≤ (1 - q₀) ^ r * NF ^ r := mul_nonneg (pow_nonneg (by linarith) r) (pow_nonneg hNF0 r)
    have h1 : (∑ v ∈ Y, ((Cv v).card : ℝ) ^ 2) * ((1 - q₀) ^ r * NF ^ r) ≤ Δ ^ 3 * ((1 - q₀) ^ r * NF ^ r) :=
      mul_le_mul_of_nonneg_right hsq hq'
    have hY0 : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
    have h2 : (Y.card : ℝ) * (Δ * (2 * (Y.card : ℝ) * M₀ / T₂) * NF ^ r)
        ≤ 2 * Δ ^ 5 * M₀ / (T₁ ^ 2 * T₂) * NF ^ r := by
      have hY2 : (Y.card : ℝ) ^ 2 ≤ (Δ ^ 2 / T₁) ^ 2 := pow_le_pow_left₀ hY0 hYcard 2
      have e : (Y.card : ℝ) * (Δ * (2 * (Y.card : ℝ) * M₀ / T₂) * NF ^ r)
          = (Y.card : ℝ) ^ 2 * (2 * Δ * M₀ / T₂ * NF ^ r) := by ring
      have e2 : 2 * Δ ^ 5 * M₀ / (T₁ ^ 2 * T₂) * NF ^ r = (Δ ^ 2 / T₁) ^ 2 * (2 * Δ * M₀ / T₂ * NF ^ r) := by
        field_simp
      rw [e, e2]
      exact mul_le_mul_of_nonneg_right hY2 (by positivity)
    nlinarith
  calc ∑ ρs, ∑ v, (((G.neighborFinset x ∩ NCset G ρs v Z).card : ℝ)) ^ 2
      ≤ NF ^ r * (Δ ^ 2 + A
          + ∑ v ∈ Y, ((Cv v).card : ℝ) * (((Cv v) ∩ LowS G x T₁ T₂).card : ℝ))
        + ∑ v ∈ Y, ((Cv v).card : ℝ) * ∑ ρs ∈ Ω, filt ρs v := by rw [← hstep2]; exact hstep1
    _ ≤ NF ^ r * (Δ ^ 2 + T₁ * Δ ^ 2 + T₂ * Δ ^ 2)
        + NF ^ r * ((1 - q₀) ^ r * Δ ^ 3 + 2 * Δ ^ 5 * M₀ / (T₁ ^ 2 * T₂)) := by
          have hNFr : 0 ≤ NF ^ r := pow_nonneg hNF0 r
          have : NF ^ r * (Δ ^ 2 + A + ∑ v ∈ Y, ((Cv v).card : ℝ) * (((Cv v) ∩ LowS G x T₁ T₂).card : ℝ))
              ≤ NF ^ r * (Δ ^ 2 + T₁ * Δ ^ 2 + T₂ * Δ ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hNFr
            simp only [hCvdef] at hL ⊢
            linarith
          linarith [le_trans hstep3 hstep4]
    _ = NF ^ r * (Δ ^ 2 + T₁ * Δ ^ 2 + T₂ * Δ ^ 2 + (1 - q₀) ^ r * Δ ^ 3
          + 2 * Δ ^ 5 * M₀ / (T₁ ^ 2 * T₂)) := by ring

end KeyLemma
end OMA.Erdos1013Opus

namespace OMA.Erdos1013Opus
open Finset

section Labels
variable {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ)

/-- functions with one prescribed value -/
lemma card_fun_eq_val (a : X) (b : Fin k) :
    (univ.filter (fun g : X → Fin k => g a = b)).card * k = k ^ Fintype.card X := by
  have h : univ.filter (fun g : X → Fin k => g a = b)
      = Fintype.piFinset (fun x => if x = a then {b} else univ) := by
    ext g; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hg x; split_ifs with hx
      · subst hx; simp [hg]
      · simp
    · intro hg; have := hg a; simpa using this
  rw [h, Fintype.card_piFinset]
  rw [← Finset.prod_erase_mul _ _ (mem_univ a)]
  rw [if_pos rfl, card_singleton, mul_one]
  rw [Finset.prod_congr rfl (fun x hx => by rw [if_neg (Finset.ne_of_mem_erase hx)])]
  rw [Finset.prod_const, card_univ, Fintype.card_fin, card_erase_of_mem (mem_univ a), card_univ]
  rw [← pow_succ]
  congr 1
  have : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨a⟩
  omega

/-- functions with prescribed values on a set T -/
lemma card_fun_prescribed (T : Finset X) (f : X → Fin k) :
    (univ.filter (fun g : X → Fin k => ∀ x ∈ T, g x = f x)).card = k ^ (Fintype.card X - T.card) := by
  have h : univ.filter (fun g : X → Fin k => ∀ x ∈ T, g x = f x)
      = Fintype.piFinset (fun x => if x ∈ T then {f x} else univ) := by
    ext g; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hg x; split_ifs with hx
      · simp [hg x hx]
      · simp
    · intro hg x hx; have := hg x; rw [if_pos hx] at this; simpa using this
  rw [h, Fintype.card_piFinset]
  have : ∀ x, ((if x ∈ T then ({f x} : Finset (Fin k)) else univ).card) = if x ∈ T then 1 else k := by
    intro x; split_ifs <;> simp
  simp only [this]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset X)) (p := fun x => x ∈ T)
  have h2 : (univ.filter (fun x => x ∈ T)) = T := by ext x; simp
  rw [h2, card_univ] at h1
  omega

/-- two distinct points get equal labels with probability 1/k -/
lemma card_fun_eq_pair (a c : X) (hac : a ≠ c) :
    (univ.filter (fun g : X → Fin k => g a = g c)).card * k = k ^ Fintype.card X := by
  have hsplit : univ.filter (fun g : X → Fin k => g a = g c)
      = (univ : Finset (Fin k)).biUnion
          (fun b => univ.filter (fun g : X → Fin k => ∀ x ∈ ({a, c} : Finset X), g x = (fun _ => b) x)) := by
    ext g; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_insert, mem_singleton]
    constructor
    · intro h; exact ⟨g c, fun x hx => by rcases hx with rfl | rfl <;> simp [h]⟩
    · rintro ⟨b, hb⟩; rw [hb a (Or.inl rfl), hb c (Or.inr rfl)]
  rw [hsplit, Finset.card_biUnion]
  · simp only [card_fun_prescribed, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.card_pair hac]
    have : 2 ≤ Fintype.card X := by
      rw [← Finset.card_univ]
      calc 2 = ({a, c} : Finset X).card := (Finset.card_pair hac).symm
        _ ≤ _ := Finset.card_le_univ _
    rw [mul_comm, ← mul_assoc, ← pow_two, ← pow_add]
    congr 1; omega
  · intro b1 _ b2 _ hb
    rw [Function.onFun, Finset.disjoint_left]
    intro g h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hb ((h1 a (by simp)).symm.trans (h2 a (by simp)))

/-- three distinct points: g a = g c and g b = g c with probability 1/k^2 -/
lemma card_fun_eq_triple (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (univ.filter (fun g : X → Fin k => g a = g c ∧ g b = g c)).card * k ^ 2 = k ^ Fintype.card X := by
  have hsplit : univ.filter (fun g : X → Fin k => g a = g c ∧ g b = g c)
      = (univ : Finset (Fin k)).biUnion
          (fun e => univ.filter (fun g : X → Fin k => ∀ x ∈ ({a, b, c} : Finset X), g x = (fun _ => e) x)) := by
    ext g; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨g c, fun x hx => by rcases hx with rfl | rfl | rfl <;> simp [h1, h2]⟩
    · rintro ⟨e, he⟩
      exact ⟨by rw [he a (Or.inl rfl), he c (Or.inr (Or.inr rfl))],
        by rw [he b (Or.inr (Or.inl rfl)), he c (Or.inr (Or.inr rfl))]⟩
  have hcard3 : ({a, b, c} : Finset X).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  rw [hsplit, Finset.card_biUnion]
  · simp only [card_fun_prescribed, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hcard3]
    have : 3 ≤ Fintype.card X := by
      rw [← Finset.card_univ, ← hcard3]; exact Finset.card_le_univ _
    rw [show k * k ^ (Fintype.card X - 3) * k ^ 2 = k ^ (3 + (Fintype.card X - 3)) by ring]
    congr 1; omega
  · intro b1 _ b2 _ hb
    rw [Function.onFun, Finset.disjoint_left]
    intro g h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hb ((h1 a (by simp)).symm.trans (h2 a (by simp)))


/-- product over rounds -/
lemma card_rounds {r : ℕ} (P : Fin r → (X → Fin k) → Prop) [∀ i g, Decidable (P i g)] :
    (univ.filter (fun L : Fin r → X → Fin k => ∀ i, P i (L i))).card
      = ∏ i, (univ.filter (fun g : X → Fin k => P i g)).card := by
  have h : univ.filter (fun L : Fin r → X → Fin k => ∀ i, P i (L i))
      = Fintype.piFinset (fun i => univ.filter (fun g : X → Fin k => P i g)) := by
    ext L; simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset]

end Labels
end OMA.Erdos1013Opus

namespace OMA.Erdos1013Opus
open Finset

section Partition
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- the MinHash partition: coordinate i is the label of the round-i pivot -/
noncomputable def part {r k : ℕ} (ρs : Fin r → (V ≃ Fin (Fintype.card V))) (L : Fin r → V → Fin k)
    (u : V) : Fin r → Fin k := fun i => L i (piv G (ρs i) u)

lemma part_eq_iff {r k : ℕ} (ρs : Fin r → (V ≃ Fin (Fintype.card V))) (L : Fin r → V → Fin k) (u w : V) :
    part G ρs L w = part G ρs L u ↔ ∀ i, L i (piv G (ρs i) w) = L i (piv G (ρs i) u) := by
  unfold part; constructor
  · intro h i; exact congrFun h i
  · intro h; funext i; exact h i

/-- a neighbour of v falls in v's part with probability exactly k^-r -/
lemma card_match (htf : G.CliqueFree 3) {r k : ℕ} (ρs : Fin r → (V ≃ Fin (Fintype.card V)))
    {v w : V} (hvw : G.Adj v w) :
    ((univ.filter (fun L : Fin r → V → Fin k => part G ρs L w = part G ρs L v)).card : ℝ)
      * (k : ℝ) ^ r = ((k : ℝ) ^ Fintype.card V) ^ r := by
  have h : univ.filter (fun L : Fin r → V → Fin k => part G ρs L w = part G ρs L v)
      = univ.filter (fun L : Fin r → V → Fin k =>
          ∀ i, (fun i (g : V → Fin k) => g (piv G (ρs i) w) = g (piv G (ρs i) v)) i (L i)) := by
    ext L; simp only [mem_filter, mem_univ, true_and]; exact part_eq_iff G ρs L v w
  rw [h, card_rounds (X := V) k (fun i (g : V → Fin k) => g (piv G (ρs i) w) = g (piv G (ρs i) v))]
  push_cast
  rw [← Fin.prod_const r (k : ℝ), ← Fin.prod_const r ((k : ℝ) ^ Fintype.card V),
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  have hne : piv G (ρs i) w ≠ piv G (ρs i) v := (piv_ne_of_adj G htf (ρs i) hvw).symm
  have := card_fun_eq_pair (X := V) k _ _ hne
  exact_mod_cast this


/-- two neighbours of v both fall in v's part: probability <= k^-2r + k^-r * #(shared rounds) -/
lemma card_match2 (htf : G.CliqueFree 3) {r k : ℕ} (hk : 1 ≤ k) (ρs : Fin r → (V ≃ Fin (Fintype.card V)))
    {v w w' : V} (hvw : G.Adj v w) (hvw' : G.Adj v w') :
    ((univ.filter (fun L : Fin r → V → Fin k =>
        part G ρs L w = part G ρs L v ∧ part G ρs L w' = part G ρs L v)).card : ℝ)
      ≤ ((k : ℝ) ^ Fintype.card V) ^ r * (1 / ((k : ℝ) ^ r) ^ 2
          + ((univ.filter (fun i : Fin r => piv G (ρs i) w = piv G (ρs i) w')).card : ℝ) / (k : ℝ) ^ r) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h : univ.filter (fun L : Fin r → V → Fin k =>
        part G ρs L w = part G ρs L v ∧ part G ρs L w' = part G ρs L v)
      = univ.filter (fun L : Fin r → V → Fin k =>
          ∀ i, (fun i (g : V → Fin k) => g (piv G (ρs i) w) = g (piv G (ρs i) v)
            ∧ g (piv G (ρs i) w') = g (piv G (ρs i) v)) i (L i)) := by
    ext L; simp only [mem_filter, mem_univ, true_and, part_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩ i; exact ⟨h1 i, h2 i⟩
    · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  rw [h, card_rounds (X := V) k (fun i (g : V → Fin k) => g (piv G (ρs i) w) = g (piv G (ρs i) v)
            ∧ g (piv G (ρs i) w') = g (piv G (ρs i) v))]
  push_cast
  -- each factor
  have hfac : ∀ i : Fin r, ((univ.filter (fun g : V → Fin k => g (piv G (ρs i) w) = g (piv G (ρs i) v)
            ∧ g (piv G (ρs i) w') = g (piv G (ρs i) v))).card : ℝ)
      = (k : ℝ) ^ Fintype.card V / (k : ℝ) ^ 2 * (if piv G (ρs i) w = piv G (ρs i) w' then (k : ℝ) else 1) := by
    intro i
    have ha : piv G (ρs i) w ≠ piv G (ρs i) v := (piv_ne_of_adj G htf (ρs i) hvw).symm
    have hb : piv G (ρs i) w' ≠ piv G (ρs i) v := (piv_ne_of_adj G htf (ρs i) hvw').symm
    split_ifs with hs
    · rw [← hs]
      simp only [and_self]
      have := card_fun_eq_pair (X := V) k _ _ ha
      have h2 : ((univ.filter (fun g : V → Fin k => g (piv G (ρs i) w) = g (piv G (ρs i) v))).card : ℝ) * k
          = (k : ℝ) ^ Fintype.card V := by exact_mod_cast this
      field_simp
      linarith
    · have := card_fun_eq_triple (X := V) k _ _ _ hs ha hb
      have h2 : ((univ.filter (fun g : V → Fin k => g (piv G (ρs i) w) = g (piv G (ρs i) v)
            ∧ g (piv G (ρs i) w') = g (piv G (ρs i) v))).card : ℝ) * k ^ 2
          = (k : ℝ) ^ Fintype.card V := by exact_mod_cast this
      field_simp
      linarith
  rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  set s := (univ.filter (fun i : Fin r => piv G (ρs i) w = piv G (ρs i) w')).card with hs
  have hsr : s ≤ r := by
    rw [hs]; calc _ ≤ (univ : Finset (Fin r)).card := Finset.card_filter_le _ _
      _ = r := by simp
  have hks : (k : ℝ) ^ s ≤ 1 + (k : ℝ) ^ r * s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0]; simp
    · have h1 : (k : ℝ) ^ s ≤ (k : ℝ) ^ r := pow_le_pow_right₀ (by exact_mod_cast hk) hsr
      have h2 : (k : ℝ) ^ r ≤ (k : ℝ) ^ r * s := by
        have : (1 : ℝ) ≤ s := by exact_mod_cast h0
        nlinarith [pow_pos hk0 r]
      linarith
  have hkr : (0 : ℝ) < (k : ℝ) ^ r := pow_pos hk0 r
  have hkN : (0 : ℝ) < (k : ℝ) ^ Fintype.card V := pow_pos hk0 _
  have hgoal : ((k : ℝ) ^ Fintype.card V / (k : ℝ) ^ 2) ^ r * (k : ℝ) ^ s
      = ((k : ℝ) ^ Fintype.card V) ^ r * ((k : ℝ) ^ s / ((k : ℝ) ^ r) ^ 2) := by
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm 2 r]; field_simp; rw [← pow_mul]
  rw [hgoal]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hkN.le r)
  rw [div_le_iff₀ (by positivity)]
  have : (1 / ((k : ℝ) ^ r) ^ 2 + (s : ℝ) / (k : ℝ) ^ r) * ((k : ℝ) ^ r) ^ 2 = 1 + (k : ℝ) ^ r * s := by
    field_simp
  rw [this]; exact hks


/-- one coordinate: two distinct points share the label in round i with probability 1/k -/
lemma card_coord {r k : ℕ} (hk : 1 ≤ k) (i : Fin r) {z p : V} (hzp : z ≠ p) :
    ((univ.filter (fun L : Fin r → V → Fin k => L i z = L i p)).card : ℝ) * k
      = ((k : ℝ) ^ Fintype.card V) ^ r := by
  have h : univ.filter (fun L : Fin r → V → Fin k => L i z = L i p)
      = univ.filter (fun L : Fin r → V → Fin k =>
          ∀ j, (fun j (g : V → Fin k) => j = i → g z = g p) j (L j)) := by
    ext L; simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h j hj; subst hj; exact h
    · intro h; exact h i rfl
  rw [h, card_rounds (X := V) k (fun j (g : V → Fin k) => j = i → g z = g p)]
  push_cast
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  have h1 : ((univ.filter (fun g : V → Fin k => i = i → g z = g p)).card : ℝ) * k
      = (k : ℝ) ^ Fintype.card V := by
    have := card_fun_eq_pair (X := V) k z p hzp
    simp only [forall_const]
    exact_mod_cast this
  have h2 : ∀ j ∈ (univ : Finset (Fin r)).erase i,
      ((univ.filter (fun g : V → Fin k => j = i → g z = g p)).card : ℝ) = (k : ℝ) ^ Fintype.card V := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have : univ.filter (fun g : V → Fin k => j = i → g z = g p) = univ := by
      ext g; simp [hji]
    rw [this, card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  rw [Finset.prod_congr rfl h2, Finset.prod_const, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin]
  have hr : 0 < r := Fin.pos i
  calc ((univ.filter (fun g : V → Fin k => i = i → g z = g p)).card : ℝ)
        * ((k : ℝ) ^ Fintype.card V) ^ (r - 1) * k
      = (((univ.filter (fun g : V → Fin k => i = i → g z = g p)).card : ℝ) * k)
        * ((k : ℝ) ^ Fintype.card V) ^ (r - 1) := by ring
    _ = ((k : ℝ) ^ Fintype.card V) ^ r := by
        rw [h1, ← pow_succ']; congr 1; omega


/-- pivots of the big blocks (meeting N(v) in at least Zb vertices) -/
noncomputable def bigPiv (ρ : V ≃ Fin (Fintype.card V)) (v : V) (Zb : ℝ) : Finset V :=
  ((G.neighborFinset v).filter (fun w => Zb ≤ (blockMeet G ρ v w : ℝ))).image (piv G ρ)

lemma card_bigPiv (ρ : V ≃ Fin (Fintype.card V)) (v : V) (Zb : ℝ) :
    ((bigPiv G ρ v Zb).card : ℝ) * Zb ≤ G.degree v := by
  have hfib : ∀ z ∈ bigPiv G ρ v Zb,
      Zb ≤ (((G.neighborFinset v).filter (fun c' => piv G ρ c' = z)).card : ℝ) := by
    intro z hz
    unfold bigPiv at hz
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    exact (mem_filter.1 hw).2
  have hdisj : ((bigPiv G ρ v Zb).biUnion (fun z => (G.neighborFinset v).filter (fun c' => piv G ρ c' = z))).card
      = ∑ z ∈ bigPiv G ρ v Zb, ((G.neighborFinset v).filter (fun c' => piv G ρ c' = z)).card := by
    apply Finset.card_biUnion
    intro z1 _ z2 _ hz
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    exact hz ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  have hsub : (bigPiv G ρ v Zb).biUnion (fun z => (G.neighborFinset v).filter (fun c' => piv G ρ c' = z))
      ⊆ G.neighborFinset v := by
    intro c hc; obtain ⟨z, _, hc⟩ := mem_biUnion.1 hc; exact (mem_filter.1 hc).1
  have h1 := Finset.card_le_card hsub
  rw [hdisj] at h1
  have h2 : ((bigPiv G ρ v Zb).card : ℝ) * Zb
      ≤ ∑ z ∈ bigPiv G ρ v Zb, (((G.neighborFinset v).filter (fun c' => piv G ρ c' = z)).card : ℝ) := by
    calc ((bigPiv G ρ v Zb).card : ℝ) * Zb = ∑ z ∈ bigPiv G ρ v Zb, Zb := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hfib
  have h3 : (∑ z ∈ bigPiv G ρ v Zb, (((G.neighborFinset v).filter (fun c' => piv G ρ c' = z)).card : ℝ))
      ≤ G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact_mod_cast h1
  linarith

set_option maxHeartbeats 2000000 in
/-- LABEL LEMMA: for fixed orders, vertex v and a set W ⊆ N(v), with Cap = neighbours in a big block
(>= Zb) in some round, Sm = neighbours in small blocks (< Zs) in all rounds, Mid = the rest:
  #{L : own(v) >= |Sm|/K + dev + a₂} <= k^{N r} (r (Δ/Zb)/k + |Mid|/(K a₂) + |Sm|(1 + r Zs)/(K dev²)). -/
lemma label_fail (htf : G.CliqueFree 3) {r k : ℕ} (hk : 1 ≤ k) (ρs : Fin r → (V ≃ Fin (Fintype.card V)))
    (v : V) (W : Finset V) (hW : W ⊆ G.neighborFinset v) (Δ : ℝ) (hdv : (G.degree v : ℝ) ≤ Δ)
    (Zb Zs dev a₂ : ℝ) (hZb : 0 < Zb) (hdev : 0 < dev) (ha₂ : 0 < a₂) :
    ((univ.filter (fun L : Fin r → V → Fin k =>
        ((W.filter (fun w => ∀ i, (blockMeet G (ρs i) v w : ℝ) < Zs)).card : ℝ) / (k : ℝ) ^ r + dev + a₂
          ≤ ((W.filter (fun w => part G ρs L w = part G ρs L v)).card : ℝ))).card : ℝ)
      ≤ ((k : ℝ) ^ Fintype.card V) ^ r *
        (r * (Δ / Zb) / k
          + ((W.filter (fun w => ¬ (∃ i, Zb ≤ (blockMeet G (ρs i) v w : ℝ)) ∧
              ¬ (∀ i, (blockMeet G (ρs i) v w : ℝ) < Zs))).card : ℝ) / ((k : ℝ) ^ r * a₂)
          + ((W.filter (fun w => ∀ i, (blockMeet G (ρs i) v w : ℝ) < Zs)).card : ℝ) * (1 + r * Zs)
              / ((k : ℝ) ^ r * dev ^ 2)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < (k : ℝ) ^ r := pow_pos hk0 r
  set T := ((k : ℝ) ^ Fintype.card V) ^ r with hT
  have hT0 : 0 ≤ T := by positivity
  set Ωl := (univ : Finset (Fin r → V → Fin k))
  have hΩl : (Ωl.card : ℝ) = T := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast; ring
  set Cap := W.filter (fun w => ∃ i, Zb ≤ (blockMeet G (ρs i) v w : ℝ))
  set Sm := W.filter (fun w => ∀ i, (blockMeet G (ρs i) v w : ℝ) < Zs)
  set Mid := W.filter (fun w => ¬ (∃ i, Zb ≤ (blockMeet G (ρs i) v w : ℝ)) ∧
              ¬ (∀ i, (blockMeet G (ρs i) v w : ℝ) < Zs))
  set mt : Finset V → (Fin r → V → Fin k) → ℝ := fun S L =>
    ((S.filter (fun w => part G ρs L w = part G ρs L v)).card : ℝ)
  have hadj : ∀ w ∈ W, G.Adj v w := fun w hw => (SimpleGraph.mem_neighborFinset _ _ _).1 (hW hw)
  -- decomposition
  have hdecomp : ∀ L, mt W L ≤ mt Cap L + mt Mid L + mt Sm L := by
    intro L
    simp only [mt]
    have hsub : W.filter (fun w => part G ρs L w = part G ρs L v)
        ⊆ (Cap.filter (fun w => part G ρs L w = part G ρs L v) ∪
            Mid.filter (fun w => part G ρs L w = part G ρs L v)) ∪
          Sm.filter (fun w => part G ρs L w = part G ρs L v) := by
      intro w hw
      rw [mem_filter] at hw
      by_cases hc : ∃ i, Zb ≤ (blockMeet G (ρs i) v w : ℝ)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨hw.1, hc⟩, hw.2⟩))
      · by_cases hs : ∀ i, (blockMeet G (ρs i) v w : ℝ) < Zs
        · exact mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨hw.1, hs⟩, hw.2⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨hw.1, hc, hs⟩, hw.2⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Cap.filter (fun w => part G ρs L w = part G ρs L v) ∪
            Mid.filter (fun w => part G ρs L w = part G ρs L v))
          (Sm.filter (fun w => part G ρs L w = part G ρs L v))
    have h3 := Finset.card_union_le (Cap.filter (fun w => part G ρs L w = part G ρs L v))
            (Mid.filter (fun w => part G ρs L w = part G ρs L v))
    have : (W.filter (fun w => part G ρs L w = part G ρs L v)).card ≤
        (Cap.filter (fun w => part G ρs L w = part G ρs L v)).card +
        (Mid.filter (fun w => part G ρs L w = part G ρs L v)).card +
        (Sm.filter (fun w => part G ρs L w = part G ρs L v)).card := by omega
    exact_mod_cast this
  -- sum of match counts over labels
  have hsum_mt : ∀ S ⊆ W, ∑ L ∈ Ωl, mt S L = (S.card : ℝ) * (T / (k : ℝ) ^ r) := by
    intro S hS
    have hterm : ∀ w ∈ S, ∑ L ∈ Ωl, (if part G ρs L w = part G ρs L v then (1 : ℝ) else 0)
        = T / (k : ℝ) ^ r := by
      intro w hw
      rw [Finset.sum_boole]
      have := card_match G htf (k := k) ρs (hadj w (hS hw))
      rw [eq_div_iff hK0.ne']; exact this
    calc ∑ L ∈ Ωl, mt S L
        = ∑ L ∈ Ωl, ∑ w ∈ S, (if part G ρs L w = part G ρs L v then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro L _; simp only [mt]; rw [Finset.sum_boole]
      _ = ∑ w ∈ S, ∑ L ∈ Ωl, (if part G ρs L w = part G ρs L v then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ w ∈ S, T / (k : ℝ) ^ r := Finset.sum_congr rfl hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- events
  set A1 := Ωl.filter (fun L => 1 ≤ mt Cap L)
  set A2 := Ωl.filter (fun L => a₂ ≤ mt Mid L)
  set A3 := Ωl.filter (fun L => (Sm.card : ℝ) / (k : ℝ) ^ r + dev ≤ mt Sm L)
  have hbad_sub : Ωl.filter (fun L => (Sm.card : ℝ) / (k : ℝ) ^ r + dev + a₂ ≤ mt W L) ⊆ A1 ∪ A2 ∪ A3 := by
    intro L hL
    rw [mem_filter] at hL
    have hd := hdecomp L
    by_contra hcon
    simp only [mem_union, mem_filter, A1, A2, A3, not_or, not_and, not_le] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have hc0 : mt Cap L = 0 := by
      have := h1 (mem_univ _)
      have hnn : (0 : ℝ) ≤ mt Cap L := Nat.cast_nonneg _
      have hint : ∃ n : ℕ, mt Cap L = n := ⟨_, rfl⟩
      obtain ⟨n, hn⟩ := hint
      rw [hn] at this ⊢
      have : n < 1 := by exact_mod_cast this
      have : n = 0 := by omega
      rw [this]; simp
    have := h2 (mem_univ _)
    have := h3 (mem_univ _)
    linarith
  -- A1: union bound
  have hA1 : (A1.card : ℝ) ≤ T * (r * (Δ / Zb) / k) := by
    have hsub : A1 ⊆ (univ : Finset (Fin r)).biUnion (fun i => (bigPiv G (ρs i) v Zb).biUnion
          (fun z => Ωl.filter (fun L => L i z = L i (piv G (ρs i) v)))) := by
      intro L hL
      have h1 : 1 ≤ mt Cap L := (mem_filter.1 hL).2
      have hne : (Cap.filter (fun w => part G ρs L w = part G ρs L v)).Nonempty := by
        rw [← Finset.card_pos]; simp only [mt] at h1
        have : (0 : ℝ) < ((Cap.filter (fun w => part G ρs L w = part G ρs L v)).card : ℝ) := by linarith
        exact_mod_cast this
      obtain ⟨w, hw⟩ := hne
      rw [mem_filter] at hw
      obtain ⟨hwCap, hpart⟩ := hw
      obtain ⟨hwW, i, hi⟩ := mem_filter.1 hwCap
      rw [mem_biUnion]; refine ⟨i, mem_univ _, ?_⟩
      rw [mem_biUnion]
      refine ⟨piv G (ρs i) w, ?_, ?_⟩
      · unfold bigPiv; exact mem_image.2 ⟨w, mem_filter.2 ⟨hW hwW, hi⟩, rfl⟩
      · exact mem_filter.2 ⟨mem_univ _, (part_eq_iff G ρs L v w).1 hpart i⟩
    have hc : A1.card ≤ ∑ i : Fin r, ∑ z ∈ bigPiv G (ρs i) v Zb,
        (Ωl.filter (fun L => L i z = L i (piv G (ρs i) v))).card :=
      (card_le_card hsub).trans (card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => card_biUnion_le)))
    have hterm : ∀ i : Fin r, ∀ z ∈ bigPiv G (ρs i) v Zb,
        ((Ωl.filter (fun L => L i z = L i (piv G (ρs i) v))).card : ℝ) = T / k := by
      intro i z hz
      unfold bigPiv at hz
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
      have hadjw : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_filter.1 hw).1
      have hne : piv G (ρs i) w ≠ piv G (ρs i) v := (piv_ne_of_adj G htf (ρs i) hadjw).symm
      have := card_coord hk i hne
      rw [eq_div_iff hk0.ne']; exact this
    have hBP : ∀ i : Fin r, ((bigPiv G (ρs i) v Zb).card : ℝ) ≤ Δ / Zb := by
      intro i; rw [le_div_iff₀ hZb]; exact (card_bigPiv G (ρs i) v Zb).trans hdv
    calc (A1.card : ℝ) ≤ ∑ i : Fin r, ∑ z ∈ bigPiv G (ρs i) v Zb,
          ((Ωl.filter (fun L => L i z = L i (piv G (ρs i) v))).card : ℝ) := by exact_mod_cast hc
      _ = ∑ i : Fin r, ((bigPiv G (ρs i) v Zb).card : ℝ) * (T / k) := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_congr rfl (hterm i), Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin r, (Δ / Zb) * (T / k) := by
          apply Finset.sum_le_sum; intro i _
          exact mul_le_mul_of_nonneg_right (hBP i) (by positivity)
      _ = T * (r * (Δ / Zb) / k) := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- A2: Markov
  have hA2 : (A2.card : ℝ) ≤ T * ((Mid.card : ℝ) / ((k : ℝ) ^ r * a₂)) := by
    have h1 : (A2.card : ℝ) * a₂ ≤ ∑ L ∈ Ωl, mt Mid L := by
      calc (A2.card : ℝ) * a₂ = ∑ L ∈ A2, a₂ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ L ∈ A2, mt Mid L := Finset.sum_le_sum (fun L hL => (mem_filter.1 hL).2)
        _ ≤ ∑ L ∈ Ωl, mt Mid L := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => Nat.cast_nonneg _)
    rw [hsum_mt Mid (filter_subset _ _)] at h1
    have : (A2.card : ℝ) ≤ (Mid.card : ℝ) * (T / (k : ℝ) ^ r) / a₂ := by
      rw [le_div_iff₀ ha₂]; exact h1
    calc (A2.card : ℝ) ≤ (Mid.card : ℝ) * (T / (k : ℝ) ^ r) / a₂ := this
      _ = T * ((Mid.card : ℝ) / ((k : ℝ) ^ r * a₂)) := by field_simp
  -- A3: Chebyshev
  have hA3 : (A3.card : ℝ) ≤ T * ((Sm.card : ℝ) * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2)) := by
    have hSmW : Sm ⊆ W := filter_subset _ _
    set ind : (Fin r → V → Fin k) → V → ℝ :=
      fun L w => if part G ρs L w = part G ρs L v then (1 : ℝ) else 0 with hind
    set sf : V → V → ℝ := fun w w' =>
      ((univ.filter (fun i : Fin r => piv G (ρs i) w = piv G (ρs i) w')).card : ℝ) with hsf
    have hmt : ∀ L, mt Sm L = ∑ w ∈ Sm, ind L w := by
      intro L; simp only [mt, ind]; rw [Finset.sum_boole]
    have hpair : ∀ w ∈ Sm, ∀ w' ∈ Sm, ∑ L ∈ Ωl, ind L w * ind L w'
        ≤ T * (1 / ((k : ℝ) ^ r) ^ 2 + sf w w' / (k : ℝ) ^ r) := by
      intro w hw w' hw'
      have e : ∑ L ∈ Ωl, ind L w * ind L w'
          = ((Ωl.filter (fun L => part G ρs L w = part G ρs L v ∧ part G ρs L w' = part G ρs L v)).card : ℝ) := by
        rw [← Finset.sum_boole]; apply Finset.sum_congr rfl; intro L _; simp only [ind]
        by_cases h1 : part G ρs L w = part G ρs L v <;>
          by_cases h2 : part G ρs L w' = part G ρs L v <;> simp [h1, h2]
      rw [e]; exact card_match2 G htf hk ρs (hadj w (hSmW hw)) (hadj w' (hSmW hw'))
    have hs_sum : ∀ w ∈ Sm, ∑ w' ∈ Sm, sf w w' ≤ r * Zs := by
      intro w hw
      have e : ∑ w' ∈ Sm, sf w w'
          = ∑ i : Fin r, ((Sm.filter (fun w' => piv G (ρs i) w = piv G (ρs i) w')).card : ℝ) := by
        calc ∑ w' ∈ Sm, sf w w'
            = ∑ w' ∈ Sm, ∑ i : Fin r, (if piv G (ρs i) w = piv G (ρs i) w' then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl; intro w' _; simp only [sf]; rw [Finset.sum_boole]
          _ = ∑ i : Fin r, ∑ w' ∈ Sm, (if piv G (ρs i) w = piv G (ρs i) w' then (1 : ℝ) else 0) :=
              Finset.sum_comm
          _ = _ := by apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_boole]
      rw [e]
      have hb : ∀ i, ((Sm.filter (fun w' => piv G (ρs i) w = piv G (ρs i) w')).card : ℝ) ≤ Zs := by
        intro i
        have hsub : Sm.filter (fun w' => piv G (ρs i) w = piv G (ρs i) w')
            ⊆ (G.neighborFinset v).filter (fun c' => piv G (ρs i) c' = piv G (ρs i) w) := by
          intro c hc; rw [mem_filter] at hc ⊢; exact ⟨hW (hSmW hc.1), hc.2.symm⟩
        have h1 : ((Sm.filter (fun w' => piv G (ρs i) w = piv G (ρs i) w')).card : ℝ)
            ≤ (blockMeet G (ρs i) v w : ℝ) := by
          unfold blockMeet; exact_mod_cast card_le_card hsub
        have h2 := (mem_filter.1 hw).2 i
        linarith
      calc ∑ i : Fin r, ((Sm.filter (fun w' => piv G (ρs i) w = piv G (ρs i) w')).card : ℝ)
          ≤ ∑ i : Fin r, Zs := Finset.sum_le_sum (fun i _ => hb i)
        _ = r * Zs := by rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsecond : ∑ L ∈ Ωl, mt Sm L ^ 2
        ≤ T * ((Sm.card : ℝ) ^ 2 / ((k : ℝ) ^ r) ^ 2) + T / (k : ℝ) ^ r * ((Sm.card : ℝ) * (r * Zs)) := by
      have e1 : ∑ L ∈ Ωl, mt Sm L ^ 2 = ∑ w ∈ Sm, ∑ w' ∈ Sm, ∑ L ∈ Ωl, ind L w * ind L w' := by
        calc ∑ L ∈ Ωl, mt Sm L ^ 2 = ∑ L ∈ Ωl, ∑ w ∈ Sm, ∑ w' ∈ Sm, ind L w * ind L w' := by
              apply Finset.sum_congr rfl; intro L _; rw [hmt L, sq, Finset.sum_mul_sum]
          _ = ∑ w ∈ Sm, ∑ L ∈ Ωl, ∑ w' ∈ Sm, ind L w * ind L w' := Finset.sum_comm
          _ = _ := by apply Finset.sum_congr rfl; intro w _; exact Finset.sum_comm
      rw [e1]
      calc ∑ w ∈ Sm, ∑ w' ∈ Sm, ∑ L ∈ Ωl, ind L w * ind L w'
          ≤ ∑ w ∈ Sm, ∑ w' ∈ Sm, T * (1 / ((k : ℝ) ^ r) ^ 2 + sf w w' / (k : ℝ) ^ r) :=
            Finset.sum_le_sum (fun w hw => Finset.sum_le_sum (fun w' hw' => hpair w hw w' hw'))
        _ = ∑ w ∈ Sm, ((Sm.card : ℝ) * (T * (1 / ((k : ℝ) ^ r) ^ 2))
              + T / (k : ℝ) ^ r * ∑ w' ∈ Sm, sf w w') := by
            apply Finset.sum_congr rfl; intro w _
            rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro w' _; ring
        _ ≤ ∑ w ∈ Sm, ((Sm.card : ℝ) * (T * (1 / ((k : ℝ) ^ r) ^ 2)) + T / (k : ℝ) ^ r * (r * Zs)) := by
            apply Finset.sum_le_sum; intro w hw
            have := hs_sum w hw
            have hTK : 0 ≤ T / (k : ℝ) ^ r := by positivity
            nlinarith
        _ = T * ((Sm.card : ℝ) ^ 2 / ((k : ℝ) ^ r) ^ 2) + T / (k : ℝ) ^ r * ((Sm.card : ℝ) * (r * Zs)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    set μ := (Sm.card : ℝ) / (k : ℝ) ^ r with hμ
    have hvar : ∑ L ∈ Ωl, (mt Sm L - μ) ^ 2 ≤ T / (k : ℝ) ^ r * ((Sm.card : ℝ) * (r * Zs)) := by
      have hexp : ∑ L ∈ Ωl, (mt Sm L - μ) ^ 2
          = ∑ L ∈ Ωl, mt Sm L ^ 2 - 2 * μ * ∑ L ∈ Ωl, mt Sm L + μ ^ 2 * (Ωl.card : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.card_eq_sum_ones, Nat.cast_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro L _; push_cast; ring
      rw [hexp, hsum_mt Sm hSmW, hΩl]
      have hμ2 : T * ((Sm.card : ℝ) ^ 2 / ((k : ℝ) ^ r) ^ 2) = μ ^ 2 * T := by rw [hμ]; ring
      have hμ3 : 2 * μ * ((Sm.card : ℝ) * (T / (k : ℝ) ^ r)) = 2 * (μ ^ 2 * T) := by rw [hμ]; ring
      linarith [hsecond]
    have hdev2 : 0 < dev ^ 2 := by positivity
    have hcheb : (A3.card : ℝ) * dev ^ 2 ≤ ∑ L ∈ Ωl, (mt Sm L - μ) ^ 2 := by
      calc (A3.card : ℝ) * dev ^ 2 = ∑ L ∈ A3, dev ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ L ∈ A3, (mt Sm L - μ) ^ 2 := by
            apply Finset.sum_le_sum; intro L hL
            have h := (mem_filter.1 hL).2
            have h0 : dev ≤ mt Sm L - μ := by linarith [hμ]
            nlinarith
        _ ≤ ∑ L ∈ Ωl, (mt Sm L - μ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have h1 : (A3.card : ℝ) ≤ T / (k : ℝ) ^ r * ((Sm.card : ℝ) * (r * Zs)) / dev ^ 2 :=
      (le_div_iff₀ hdev2).2 (hcheb.trans hvar)
    have e : T * ((Sm.card : ℝ) * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2))
        = T / (k : ℝ) ^ r * ((Sm.card : ℝ) * (r * Zs)) / dev ^ 2
          + T * (Sm.card : ℝ) / ((k : ℝ) ^ r * dev ^ 2) := by
      field_simp; ring
    have h2 : 0 ≤ T * (Sm.card : ℝ) / ((k : ℝ) ^ r * dev ^ 2) := by positivity
    linarith
  calc _ ≤ ((A1 ∪ A2 ∪ A3).card : ℝ) := by exact_mod_cast Finset.card_le_card hbad_sub
    _ ≤ (A1.card : ℝ) + A2.card + A3.card := by
        have h1 := Finset.card_union_le (A1 ∪ A2) A3
        have h2 := Finset.card_union_le A1 A2
        have : (A1 ∪ A2 ∪ A3).card ≤ A1.card + A2.card + A3.card := by omega
        exact_mod_cast this
    _ ≤ T * (r * (Δ / Zb) / k) + T * ((Mid.card : ℝ) / ((k : ℝ) ^ r * a₂))
          + T * ((Sm.card : ℝ) * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2)) := by linarith
    _ = _ := by ring

end Partition
end OMA.Erdos1013Opus

namespace OMA.Erdos1013Opus
open Finset

section Thm3Struct
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- neighbours of v that are mid-sized in some round and never big -/
noncomputable def MidS {r : ℕ} (ρs : Fin r → (V ≃ Fin (Fintype.card V))) (v : V) (Zs Zb : ℝ) :
    Finset V :=
  (G.neighborFinset v).filter (fun w => (∀ i, (blockMeet G (ρs i) v w : ℝ) < Zb) ∧
    ∃ i, Zs ≤ (blockMeet G (ρs i) v w : ℝ))

/-- uncovered neighbours of v -/
def Wunc {t : ℕ} (c : Fin t → V) (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun w => ∀ i, c i ∉ G.neighborFinset w)

/-- uncovered neighbours of v that are small in every round -/
noncomputable def SmS {t r : ℕ} (c : Fin t → V) (ρs : Fin r → (V ≃ Fin (Fintype.card V))) (v : V)
    (Zs : ℝ) : Finset V :=
  (Wunc G c v).filter (fun w => ∀ i, (blockMeet G (ρs i) v w : ℝ) < Zs)

/-- uncovered neighbours of v in v's part -/
noncomputable def own {t r k : ℕ} (c : Fin t → V) (ρs : Fin r → (V ≃ Fin (Fintype.card V)))
    (L : Fin r → V → Fin k) (v : V) : ℕ :=
  ((Wunc G c v).filter (fun w => part G ρs L w = part G ρs L v)).card

lemma exists_mul_card_le {ι : Type*} [Fintype ι] [Nonempty ι] (F : ι → ℝ) :
    ∃ i, F i * Fintype.card ι ≤ ∑ j, F j := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  refine ⟨i0, ?_⟩
  calc F i0 * Fintype.card ι = ∑ j : ι, F i0 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j, F j := Finset.sum_le_sum (fun j _ => hi0 j (Finset.mem_univ j))

/-- phase-1 Chebyshev for arbitrary subsets S v ⊆ N(v) -/
lemma E1_bound (t : ℕ) (p : V → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (B lam : ℝ)
    (hlam : 0 < lam) (S : V → Finset V) (hS : ∀ v, S v ⊆ G.neighborFinset v)
    (hm : ∀ v, ∑ w ∈ G.neighborFinset v, (1 - ∑ u ∈ G.neighborFinset w, p u) ^ t ≤ B) :
    ∑ c : Fin t → V, wt p c * ((univ.filter (fun v => B + lam < uncS G c (S v))).card : ℝ)
      ≤ t * (∑ x, p x * ∑ v, ((G.neighborFinset x ∩ S v).card : ℝ) ^ 2) / lam ^ 2 := by
  have hlam2 : 0 < lam ^ 2 := by positivity
  have hwt0 : ∀ c : Fin t → V, 0 ≤ wt p c := fun c => Finset.prod_nonneg (fun i _ => hp0 (c i))
  have hterm0 : ∀ w, 0 ≤ (1 - ∑ u ∈ G.neighborFinset w, p u) ^ t := by
    intro w
    apply pow_nonneg
    have : ∑ u ∈ G.neighborFinset w, p u ≤ ∑ u, p u :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => hp0 u)
    linarith
  obtain ⟨mS, hmS⟩ : ∃ mS : V → ℝ,
      mS = fun v => ∑ w ∈ S v, (1 - ∑ u ∈ G.neighborFinset w, p u) ^ t := ⟨_, rfl⟩
  have hmSB : ∀ v, mS v ≤ B := by
    intro v; rw [hmS]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (hS v) (fun w _ _ => hterm0 w)).trans (hm v)
  have hpt : ∀ c : Fin t → V, ((univ.filter (fun v => B + lam < uncS G c (S v))).card : ℝ)
      ≤ ∑ v, (uncS G c (S v) - mS v) ^ 2 / lam ^ 2 := by
    intro c
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum; intro v _
    split_ifs with h
    · rw [Nat.cast_one, le_div_iff₀ hlam2, one_mul]
      have : lam ≤ uncS G c (S v) - mS v := by linarith [hmSB v]
      nlinarith
    · rw [Nat.cast_zero]; positivity
  have hvar : ∀ v, ∑ c : Fin t → V, wt p c * (uncS G c (S v) - mS v) ^ 2
      ≤ t * ∑ x, p x * ((G.neighborFinset x ∩ S v).card : ℝ) ^ 2 := by
    intro v
    have := var_uncS G (S v) t p hp0 hp1
    rw [double_countS G (S v) p] at this
    rw [hmS]; exact this
  calc ∑ c : Fin t → V, wt p c * ((univ.filter (fun v => B + lam < uncS G c (S v))).card : ℝ)
      ≤ ∑ c : Fin t → V, wt p c * ∑ v, (uncS G c (S v) - mS v) ^ 2 / lam ^ 2 :=
        Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (hpt c) (hwt0 c))
    _ = (∑ v, ∑ c : Fin t → V, wt p c * (uncS G c (S v) - mS v) ^ 2) / lam ^ 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_div]
        apply Finset.sum_congr rfl; intro v _
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro c _; ring
    _ ≤ (∑ v, t * ∑ x, p x * ((G.neighborFinset x ∩ S v).card : ℝ) ^ 2) / lam ^ 2 := by
        apply div_le_div_of_nonneg_right _ hlam2.le
        exact Finset.sum_le_sum (fun v _ => hvar v)
    _ = t * (∑ x, p x * ∑ v, ((G.neighborFinset x ∩ S v).card : ℝ) ^ 2) / lam ^ 2 := by
        congr 1
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]

/-- labels: summed failure count for fixed centres and orders -/
lemma E2_bound (htf : G.CliqueFree 3) {t r k : ℕ} (hk : 1 ≤ k) (c : Fin t → V)
    (ρs : Fin r → (V ≃ Fin (Fintype.card V))) (Δ : ℝ) (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ)
    (Zs Zb dev a₂ : ℝ) (hZs : 0 ≤ Zs) (hZb : 0 < Zb) (hdev : 0 < dev) (ha₂ : 0 < a₂) :
    ∑ L : Fin r → V → Fin k, ((univ.filter (fun v =>
        ((SmS G c ρs v Zs).card : ℝ) / (k : ℝ) ^ r + dev + a₂ ≤ (own G c ρs L v : ℝ))).card : ℝ)
      ≤ ((k : ℝ) ^ Fintype.card V) ^ r * (Fintype.card V * (r * (Δ / Zb) / k)
          + (∑ v, ((MidS G ρs v Zs Zb).card : ℝ)) / ((k : ℝ) ^ r * a₂)
          + Fintype.card V * (Δ * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < (k : ℝ) ^ r := pow_pos hk0 r
  have hT0 : (0 : ℝ) ≤ ((k : ℝ) ^ Fintype.card V) ^ r := by positivity
  have hper : ∀ v, ((univ.filter (fun L : Fin r → V → Fin k =>
        ((SmS G c ρs v Zs).card : ℝ) / (k : ℝ) ^ r + dev + a₂ ≤ (own G c ρs L v : ℝ))).card : ℝ)
      ≤ ((k : ℝ) ^ Fintype.card V) ^ r * (r * (Δ / Zb) / k
          + ((MidS G ρs v Zs Zb).card : ℝ) / ((k : ℝ) ^ r * a₂)
          + Δ * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2)) := by
    intro v
    have hW : Wunc G c v ⊆ G.neighborFinset v := filter_subset _ _
    have hdv := hdeg v
    have h := label_fail G htf hk ρs v (Wunc G c v) hW Δ hdv Zb Zs dev a₂ hZb hdev ha₂
    have hMid : ((Wunc G c v).filter (fun w => ¬ (∃ i, Zb ≤ (blockMeet G (ρs i) v w : ℝ)) ∧
              ¬ (∀ i, (blockMeet G (ρs i) v w : ℝ) < Zs))).card ≤ (MidS G ρs v Zs Zb).card := by
      apply card_le_card; intro w hw
      rw [mem_filter] at hw
      obtain ⟨hwW, h1, h2⟩ := hw
      push_neg at h1 h2
      exact mem_filter.2 ⟨hW hwW, h1, h2⟩
    have hSm : ((Wunc G c v).filter (fun w => ∀ i, (blockMeet G (ρs i) v w : ℝ) < Zs)).card
        ≤ G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact card_le_card ((filter_subset _ _).trans hW)
    have e1 : (((Wunc G c v).filter (fun w => ¬ (∃ i, Zb ≤ (blockMeet G (ρs i) v w : ℝ)) ∧
              ¬ (∀ i, (blockMeet G (ρs i) v w : ℝ) < Zs))).card : ℝ) / ((k : ℝ) ^ r * a₂)
        ≤ ((MidS G ρs v Zs Zb).card : ℝ) / ((k : ℝ) ^ r * a₂) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hMid) (by positivity)
    have e2 : (((Wunc G c v).filter (fun w => ∀ i, (blockMeet G (ρs i) v w : ℝ) < Zs)).card : ℝ)
          * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2)
        ≤ Δ * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (by exact_mod_cast hSm : (((Wunc G c v).filter
        (fun w => ∀ i, (blockMeet G (ρs i) v w : ℝ) < Zs)).card : ℝ) ≤ G.degree v).trans hdv
    have h' : ((univ.filter (fun L : Fin r → V → Fin k =>
        ((SmS G c ρs v Zs).card : ℝ) / (k : ℝ) ^ r + dev + a₂ ≤ (own G c ρs L v : ℝ))).card : ℝ)
        ≤ ((k : ℝ) ^ Fintype.card V) ^ r *
        (r * (Δ / Zb) / k
          + (((Wunc G c v).filter (fun w => ¬ (∃ i, Zb ≤ (blockMeet G (ρs i) v w : ℝ)) ∧
              ¬ (∀ i, (blockMeet G (ρs i) v w : ℝ) < Zs))).card : ℝ) / ((k : ℝ) ^ r * a₂)
          + (((Wunc G c v).filter (fun w => ∀ i, (blockMeet G (ρs i) v w : ℝ) < Zs)).card : ℝ)
              * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2)) := by
      unfold SmS own; exact h
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ hT0)
    linarith
  calc ∑ L : Fin r → V → Fin k, ((univ.filter (fun v =>
        ((SmS G c ρs v Zs).card : ℝ) / (k : ℝ) ^ r + dev + a₂ ≤ (own G c ρs L v : ℝ))).card : ℝ)
      = ∑ v, ((univ.filter (fun L : Fin r → V → Fin k =>
        ((SmS G c ρs v Zs).card : ℝ) / (k : ℝ) ^ r + dev + a₂ ≤ (own G c ρs L v : ℝ))).card : ℝ) := by
        simp only [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_comm
    _ ≤ ∑ v, ((k : ℝ) ^ Fintype.card V) ^ r * (r * (Δ / Zb) / k
          + ((MidS G ρs v Zs Zb).card : ℝ) / ((k : ℝ) ^ r * a₂)
          + Δ * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2)) := Finset.sum_le_sum (fun v _ => hper v)
    _ = _ := by
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, Finset.sum_div]


set_option maxHeartbeats 2000000 in
/-- THEOREM 3, probabilistic core: centres, orders and labels with few exceptional vertices. -/
theorem thm3_exists [Nonempty V] (htf : G.CliqueFree 3) (t : ℕ) (ht : 1 ≤ t) (Δ : ℝ) (hΔ0 : 0 < Δ)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) (hΔ : ((t : ℝ) + 1) * Δ ≤ Fintype.card V)
    (r k : ℕ) (hk : 1 ≤ k) (T₁ T₂ M₀ : ℝ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₂Δ : T₂ ≤ Δ)
    (hM₀ : 0 < M₀) (Zs : ℝ) (hZs0 : 0 ≤ Zs) (lam dev a₂ : ℝ) (hlam : 0 < lam) (hdev : 0 < dev)
    (ha₂ : 0 < a₂) (Mmid : ℝ)
    (hmid : ∑ ρs : Fin r → (V ≃ Fin (Fintype.card V)),
        ∑ v, ((MidS G ρs v Zs (T₂ / (T₂ + Δ) * M₀ / 2)).card : ℝ)
        ≤ (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) ^ r * Mmid) :
    ∃ (c : Fin t → V) (ρs : Fin r → (V ≃ Fin (Fintype.card V))) (L : Fin r → V → Fin k),
      ((univ.filter (fun v => Δ * (1 - Δ / Fintype.card V) ^ t + lam
            < uncS G c (NCset G ρs v (T₂ / (T₂ + Δ) * M₀ / 2))
          ∨ ((SmS G c ρs v Zs).card : ℝ) / (k : ℝ) ^ r + dev + a₂ ≤ (own G c ρs L v : ℝ))).card : ℝ)
        ≤ t * (Δ ^ 2 + T₁ * Δ ^ 2 + T₂ * Δ ^ 2 + (1 - T₂ / (T₂ + Δ) * (T₂ / 2) / (2 * Δ)) ^ r * Δ ^ 3
               + 2 * Δ ^ 5 * M₀ / (T₁ ^ 2 * T₂)) / lam ^ 2
          + (Fintype.card V * (r * (Δ / (T₂ / (T₂ + Δ) * M₀ / 2)) / k)
          + Mmid / ((k : ℝ) ^ r * a₂)
          + Fintype.card V * (Δ * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2))) := by
  obtain ⟨p, hp, hpv⟩ := lemmaC_T G univ univ_nonempty t ht Δ hdeg hΔ
  have hp0 : ∀ x, 0 ≤ p x := hp.1.1
  have hp1 : ∑ x, p x = 1 := hp.1.2
  have hm : ∀ v, ∑ w ∈ G.neighborFinset v, (1 - ∑ u ∈ G.neighborFinset w, p u) ^ t
      ≤ Δ * (1 - Δ / Fintype.card V) ^ t := fun v => hpv v (mem_univ v)
  have hwt0 : ∀ c : Fin t → V, 0 ≤ wt p c := fun c => Finset.prod_nonneg (fun i _ => hp0 (c i))
  have hNF0 : (0 : ℝ) < (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) := by
    have : 0 < Fintype.card (V ≃ Fin (Fintype.card V)) :=
      Fintype.card_pos_iff.2 ⟨Fintype.equivFin V⟩
    exact_mod_cast this
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hTl0 : (0 : ℝ) < ((k : ℝ) ^ Fintype.card V) ^ r := by positivity
  have hZb0 : 0 < T₂ / (T₂ + Δ) * M₀ / 2 := by positivity
  have hcardρ : ((Fintype.card (Fin r → (V ≃ Fin (Fintype.card V))) : ℕ) : ℝ)
      = (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) ^ r := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hcardL : ((Fintype.card (Fin r → V → Fin k) : ℕ) : ℝ) = ((k : ℝ) ^ Fintype.card V) ^ r := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  set B := Δ * (1 - Δ / Fintype.card V) ^ t with hB
  set Zb := T₂ / (T₂ + Δ) * M₀ / 2 with hZb
  set Mkey := Δ ^ 2 + T₁ * Δ ^ 2 + T₂ * Δ ^ 2 + (1 - T₂ / (T₂ + Δ) * (T₂ / 2) / (2 * Δ)) ^ r * Δ ^ 3
               + 2 * Δ ^ 5 * M₀ / (T₁ ^ 2 * T₂) with hMkey
  set NF := (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) with hNF
  set Tl := ((k : ℝ) ^ Fintype.card V) ^ r with hTl
  obtain ⟨Bnd, hBnd⟩ : ∃ Bnd : ℝ, Bnd = t * Mkey / lam ^ 2
      + (Fintype.card V * (r * (Δ / Zb) / k) + Mmid / ((k : ℝ) ^ r * a₂)
        + Fintype.card V * (Δ * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2))) := ⟨_, rfl⟩
  rw [← hBnd]
  obtain ⟨F1, hF1⟩ : ∃ F1 : (Fin t → V) → (Fin r → (V ≃ Fin (Fintype.card V))) → ℝ,
      F1 = fun c ρs => ((univ.filter (fun v => B + lam < uncS G c (NCset G ρs v Zb))).card : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2 : (Fin t → V) → (Fin r → (V ≃ Fin (Fintype.card V))) →
      (Fin r → V → Fin k) → ℝ,
      F2 = fun c ρs L => ((univ.filter (fun v => ((SmS G c ρs v Zs).card : ℝ) / (k : ℝ) ^ r + dev + a₂
        ≤ (own G c ρs L v : ℝ))).card : ℝ) := ⟨_, rfl⟩
  have hsplit : ∀ c ρs L, ((univ.filter (fun v => B + lam < uncS G c (NCset G ρs v Zb)
          ∨ ((SmS G c ρs v Zs).card : ℝ) / (k : ℝ) ^ r + dev + a₂ ≤ (own G c ρs L v : ℝ))).card : ℝ)
      ≤ F1 c ρs + F2 c ρs L := by
    intro c ρs L
    simp only [hF1, hF2]
    rw [Finset.filter_or]
    exact_mod_cast Finset.card_union_le _ _
  have hLex : ∀ c ρs, ∃ L, F2 c ρs L * Tl ≤ ∑ L', F2 c ρs L' := by
    intro c ρs
    haveI : Nonempty (Fin r → V → Fin k) := ⟨fun _ _ => ⟨0, hk⟩⟩
    obtain ⟨L, hL⟩ := exists_mul_card_le (F2 c ρs)
    exact ⟨L, by rw [← hcardL]; exact hL⟩
  choose Lsel hLsel using hLex
  obtain ⟨Gf, hGf⟩ : ∃ Gf : (Fin t → V) → (Fin r → (V ≃ Fin (Fintype.card V))) → ℝ,
      Gf = fun c ρs => F1 c ρs + (∑ L', F2 c ρs L') / Tl := ⟨_, rfl⟩
  -- part A: phase-1 failures
  have hA : ∑ c : Fin t → V, wt p c * ∑ ρs, F1 c ρs ≤ t * (NF ^ r * Mkey) / lam ^ 2 := by
    calc ∑ c : Fin t → V, wt p c * ∑ ρs, F1 c ρs
        = ∑ ρs : Fin r → (V ≃ Fin (Fintype.card V)), ∑ c : Fin t → V, wt p c * F1 c ρs := by
          simp only [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ ρs : Fin r → (V ≃ Fin (Fintype.card V)),
            t * (∑ x, p x * ∑ v, ((G.neighborFinset x ∩ NCset G ρs v Zb).card : ℝ) ^ 2) / lam ^ 2 := by
          apply Finset.sum_le_sum; intro ρs _
          rw [hF1]
          exact E1_bound G t p hp0 hp1 B lam hlam (fun v => NCset G ρs v Zb)
            (fun v => filter_subset _ _) hm
      _ = t * (∑ x, p x * ∑ ρs : Fin r → (V ≃ Fin (Fintype.card V)),
            ∑ v, ((G.neighborFinset x ∩ NCset G ρs v Zb).card : ℝ) ^ 2) / lam ^ 2 := by
          rw [← Finset.sum_div, ← Finset.mul_sum]; congr 2
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
      _ ≤ t * (∑ x, p x * (NF ^ r * Mkey)) / lam ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg t)
          apply Finset.sum_le_sum; intro x _
          exact mul_le_mul_of_nonneg_left
            (key_lemma G x Δ T₁ T₂ M₀ hΔ0 hT₁ hT₂ hT₂Δ hM₀ hdeg r) (hp0 x)
      _ = t * (NF ^ r * Mkey) / lam ^ 2 := by rw [← Finset.sum_mul, hp1, one_mul]
  -- part B: label failures
  have hB2 : ∀ c ρs, (∑ L', F2 c ρs L') / Tl ≤ Fintype.card V * (r * (Δ / Zb) / k)
        + (∑ v, ((MidS G ρs v Zs Zb).card : ℝ)) / ((k : ℝ) ^ r * a₂)
        + Fintype.card V * (Δ * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2)) := by
    intro c ρs
    rw [div_le_iff₀ hTl0, mul_comm, hF2]
    exact E2_bound G htf hk c ρs Δ hdeg Zs Zb dev a₂ hZs0 hZb0 hdev ha₂
  have hρ : ∀ c, ∑ ρs, (∑ L', F2 c ρs L') / Tl
      ≤ NF ^ r * (Fintype.card V * (r * (Δ / Zb) / k)) + NF ^ r * Mmid / ((k : ℝ) ^ r * a₂)
        + NF ^ r * (Fintype.card V * (Δ * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2))) := by
    intro c
    calc ∑ ρs, (∑ L', F2 c ρs L') / Tl
        ≤ ∑ ρs : Fin r → (V ≃ Fin (Fintype.card V)), (Fintype.card V * (r * (Δ / Zb) / k)
          + (∑ v, ((MidS G ρs v Zs Zb).card : ℝ)) / ((k : ℝ) ^ r * a₂)
          + Fintype.card V * (Δ * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2))) :=
          Finset.sum_le_sum (fun ρs _ => hB2 c ρs)
      _ = NF ^ r * (Fintype.card V * (r * (Δ / Zb) / k))
          + (∑ ρs : Fin r → (V ≃ Fin (Fintype.card V)), ∑ v, ((MidS G ρs v Zs Zb).card : ℝ))
            / ((k : ℝ) ^ r * a₂)
          + NF ^ r * (Fintype.card V * (Δ * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
            ← Finset.sum_div, card_univ, nsmul_eq_mul, nsmul_eq_mul, hcardρ]
      _ ≤ _ := by
          have := div_le_div_of_nonneg_right hmid (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ r * a₂)
          linarith
  have hBsum : ∑ c : Fin t → V, wt p c * ∑ ρs, (∑ L', F2 c ρs L') / Tl
      ≤ NF ^ r * (Fintype.card V * (r * (Δ / Zb) / k)) + NF ^ r * Mmid / ((k : ℝ) ^ r * a₂)
        + NF ^ r * (Fintype.card V * (Δ * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2))) := by
    calc ∑ c : Fin t → V, wt p c * ∑ ρs, (∑ L', F2 c ρs L') / Tl
        ≤ ∑ c : Fin t → V, wt p c * (NF ^ r * (Fintype.card V * (r * (Δ / Zb) / k))
          + NF ^ r * Mmid / ((k : ℝ) ^ r * a₂)
          + NF ^ r * (Fintype.card V * (Δ * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2)))) :=
          Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (hρ c) (hwt0 c))
      _ = _ := by rw [← Finset.sum_mul, sum_wt t p hp1, one_mul]
  have hGsum : ∑ c : Fin t → V, wt p c * ∑ ρs, Gf c ρs ≤ NF ^ r * Bnd := by
    have e : ∀ c, wt p c * ∑ ρs, Gf c ρs
        = wt p c * ∑ ρs, F1 c ρs + wt p c * ∑ ρs, (∑ L', F2 c ρs L') / Tl := by
      intro c; rw [hGf]; simp only; rw [Finset.sum_add_distrib, mul_add]
    rw [Finset.sum_congr rfl (fun c _ => e c), Finset.sum_add_distrib]
    have e2 : NF ^ r * Bnd = t * (NF ^ r * Mkey) / lam ^ 2
        + (NF ^ r * (Fintype.card V * (r * (Δ / Zb) / k)) + NF ^ r * Mmid / ((k : ℝ) ^ r * a₂)
        + NF ^ r * (Fintype.card V * (Δ * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2)))) := by
      rw [hBnd]; ring
    linarith
  obtain ⟨c₀, hc₀⟩ := exists_le_of_avg (fun c : Fin t → V => wt p c) (fun c => ∑ ρs, Gf c ρs)
    hwt0 (sum_wt t p hp1) _ hGsum
  haveI : Nonempty (Fin r → (V ≃ Fin (Fintype.card V))) := ⟨fun _ => Fintype.equivFin V⟩
  obtain ⟨ρs₀, hρs₀⟩ := exists_mul_card_le (Gf c₀)
  rw [hcardρ] at hρs₀
  refine ⟨c₀, ρs₀, Lsel c₀ ρs₀, ?_⟩
  have h1 := hsplit c₀ ρs₀ (Lsel c₀ ρs₀)
  have h3 : F2 c₀ ρs₀ (Lsel c₀ ρs₀) ≤ (∑ L', F2 c₀ ρs₀ L') / Tl := by
    rw [le_div_iff₀ hTl0]; exact hLsel c₀ ρs₀
  have h4 : Gf c₀ ρs₀ ≤ Bnd := by
    have hNr : 0 < NF ^ r := pow_pos hNF0 r
    have := hρs₀.trans hc₀
    rw [mul_comm (NF ^ r)] at this
    exact le_of_mul_le_mul_right this hNr
  have h5 : Gf c₀ ρs₀ = F1 c₀ ρs₀ + (∑ L', F2 c₀ ρs₀ L') / Tl := by rw [hGf]
  linarith


/-- the graph on R keeping only the edges inside a part -/
def partGraph (R : Finset V) {ι : Type*} (f : V → ι) : SimpleGraph (R : Set V) where
  Adj u v := G.Adj u v ∧ f u = f v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

instance (R : Finset V) {ι : Type*} [DecidableEq ι] (f : V → ι) :
    DecidableRel (partGraph G R f).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ f u = f v))

lemma partGraph_cliqueFree (htf : G.CliqueFree 3) (R : Finset V) {ι : Type*} (f : V → ι) :
    (partGraph G R f).CliqueFree 3 :=
  htf.comap ⟨⟨⟨Subtype.val, fun h => h.1⟩, Subtype.val_injective⟩⟩

lemma colorable_of_partGraph (R : Finset V) {ι : Type*} [Fintype ι] (f : V → ι) (m : ℕ)
    (hH : (partGraph G R f).Colorable m) :
    (G.induce (R : Set V)).Colorable (Fintype.card ι * m) := by
  obtain ⟨C⟩ := hH
  have : (G.induce (R : Set V)).Colorable (Fintype.card (ι × Fin m)) := by
    refine (SimpleGraph.Coloring.mk (fun v : (R : Set V) => (f v.1, C v)) ?_).colorable
    intro u v huv heq
    simp only [Prod.mk.injEq] at heq
    exact C.valid (show (partGraph G R f).Adj u v from ⟨by simpa using huv, heq.1⟩) heq.2
  simpa [Fintype.card_prod] using this

lemma uncS_eq_card {t : ℕ} (c : Fin t → V) (S : Finset V) :
    uncS G c S = ((S.filter (fun w => ∀ i, c i ∉ G.neighborFinset w)).card : ℝ) := by
  unfold uncS indU; rw [Finset.sum_boole]

set_option maxHeartbeats 1000000 in
/-- THEOREM 3, finite structural form: U (t neighbourhood classes), R (split into k^r parts, each
inducing small degree) and Bad (few vertices). -/
theorem thm3_struct [Nonempty V] (htf : G.CliqueFree 3) (t : ℕ) (ht : 1 ≤ t) (Δ : ℝ) (hΔ0 : 0 < Δ)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) (hΔ : ((t : ℝ) + 1) * Δ ≤ Fintype.card V)
    (r k : ℕ) (hk : 1 ≤ k) (T₁ T₂ M₀ : ℝ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₂Δ : T₂ ≤ Δ)
    (hM₀ : 0 < M₀) (Zs : ℝ) (hZs0 : 0 ≤ Zs) (hZsb : Zs ≤ T₂ / (T₂ + Δ) * M₀ / 2)
    (lam dev a₂ : ℝ) (hlam : 0 < lam) (hdev : 0 < dev) (ha₂ : 0 < a₂) (Mmid : ℝ)
    (hmid : ∑ ρs : Fin r → (V ≃ Fin (Fintype.card V)),
        ∑ v, ((MidS G ρs v Zs (T₂ / (T₂ + Δ) * M₀ / 2)).card : ℝ)
        ≤ (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) ^ r * Mmid) :
    ∃ (R Bad : Finset V) (f : V → (Fin r → Fin k)),
      (∀ w : (R : Set V), ((univ.filter ((partGraph G R f).Adj w)).card : ℝ)
          ≤ (Δ * (1 - Δ / Fintype.card V) ^ t + lam) / (k : ℝ) ^ r + dev + a₂) ∧
      ((Bad.card : ℝ) ≤ t * (Δ ^ 2 + T₁ * Δ ^ 2 + T₂ * Δ ^ 2
               + (1 - T₂ / (T₂ + Δ) * (T₂ / 2) / (2 * Δ)) ^ r * Δ ^ 3
               + 2 * Δ ^ 5 * M₀ / (T₁ ^ 2 * T₂)) / lam ^ 2
          + (Fintype.card V * (r * (Δ / (T₂ / (T₂ + Δ) * M₀ / 2)) / k)
          + Mmid / ((k : ℝ) ^ r * a₂)
          + Fintype.card V * (Δ * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2)))) ∧
      ∀ kR kB : ℕ, (partGraph G R f).Colorable kR → (G.induce (Bad : Set V)).Colorable kB →
        G.Colorable (t + k ^ r * kR + kB) := by
  obtain ⟨c, ρs, L, hexc⟩ := thm3_exists G htf t ht Δ hΔ0 hdeg hΔ r k hk T₁ T₂ M₀ hT₁ hT₂ hT₂Δ
    hM₀ Zs hZs0 lam dev a₂ hlam hdev ha₂ Mmid hmid
  set B := Δ * (1 - Δ / Fintype.card V) ^ t with hB
  set Zb := T₂ / (T₂ + Δ) * M₀ / 2 with hZb
  set Exc := univ.filter (fun v => B + lam < uncS G c (NCset G ρs v Zb) ∨
    ((SmS G c ρs v Zs).card : ℝ) / (k : ℝ) ^ r + dev + a₂ ≤ (own G c ρs L v : ℝ)) with hExc
  set U : Finset V := univ.filter (fun v => ∃ i, G.Adj (c i) v) with hU
  set R : Finset V := univ.filter (fun v => v ∉ U ∧ v ∉ Exc) with hR
  set Bad : Finset V := univ.filter (fun v => v ∉ U ∧ v ∈ Exc) with hBad
  refine ⟨R, Bad, part G ρs L, ?_, ?_, ?_⟩
  · intro w
    have hwR' : w.1 ∈ R := Finset.mem_coe.1 w.2
    obtain ⟨-, hwU, hwE⟩ := mem_filter.1 hwR'
    have hwE' : ¬ (B + lam < uncS G c (NCset G ρs w.1 Zb) ∨
        ((SmS G c ρs w.1 Zs).card : ℝ) / (k : ℝ) ^ r + dev + a₂ ≤ (own G c ρs L w.1 : ℝ)) :=
      fun h => hwE (mem_filter.2 ⟨mem_univ _, h⟩)
    push_neg at hwE'
    obtain ⟨h1, h2⟩ := hwE'
    have hcard : (univ.filter ((partGraph G R (part G ρs L)).Adj w)).card ≤ own G c ρs L w.1 := by
      unfold own
      apply Finset.card_le_card_of_injOn (fun u => u.1)
      · intro u hu
        obtain ⟨hadj, hpart⟩ := (mem_filter.1 hu).2
        have huR : u.1 ∈ R := Finset.mem_coe.1 u.2
        have huU := (mem_filter.1 huR).2.1
        show u.1 ∈ ((Wunc G c w.1).filter (fun x => part G ρs L x = part G ρs L w.1) : Set V)
        rw [Finset.mem_coe, mem_filter]
        refine ⟨mem_filter.2 ⟨(G.mem_neighborFinset _ _).2 hadj, fun i hi => huU
          (mem_filter.2 ⟨mem_univ _, i, ((G.mem_neighborFinset _ _).1 hi).symm⟩)⟩, hpart.symm⟩
      · intro u _ u' _ h; exact Subtype.ext h
    have hsm : ((SmS G c ρs w.1 Zs).card : ℝ) ≤ uncS G c (NCset G ρs w.1 Zb) := by
      rw [uncS_eq_card]
      exact_mod_cast card_le_card (fun u hu => by
        simp only [SmS, Wunc, NCset, mem_filter] at hu ⊢
        obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
        exact ⟨⟨hu1, fun i => lt_of_lt_of_le (hu3 i) hZsb⟩, hu2⟩)
    have hK0 : (0 : ℝ) < (k : ℝ) ^ r := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    calc ((univ.filter ((partGraph G R (part G ρs L)).Adj w)).card : ℝ)
        ≤ own G c ρs L w.1 := by exact_mod_cast hcard
      _ ≤ ((SmS G c ρs w.1 Zs).card : ℝ) / (k : ℝ) ^ r + dev + a₂ := h2.le
      _ ≤ (B + lam) / (k : ℝ) ^ r + dev + a₂ := by
          have : ((SmS G c ρs w.1 Zs).card : ℝ) / (k : ℝ) ^ r ≤ (B + lam) / (k : ℝ) ^ r :=
            div_le_div_of_nonneg_right (hsm.trans h1) hK0.le
          linarith
  · calc (Bad.card : ℝ) ≤ Exc.card := by
          have hsub : Bad ⊆ Exc := by
            intro v hv
            have hv' : v ∈ univ.filter (fun v => v ∉ U ∧ v ∈ Exc) := hv
            exact (mem_filter.1 hv').2.2
          exact_mod_cast card_le_card hsub
      _ ≤ _ := hexc
  · intro kR kB hRc hBc
    have hUcol : (G.induce (U : Set V)).Colorable t := by
      have hex : ∀ v : (U : Set V), ∃ i, G.Adj (c i) v := by
        intro ⟨v, hv⟩
        exact (Finset.mem_filter.1 hv).2
      refine ⟨SimpleGraph.Coloring.mk (fun v => Classical.choose (hex v)) ?_⟩
      intro v w hvw heq
      have h1 := Classical.choose_spec (hex v)
      have h2 := Classical.choose_spec (hex w)
      rw [heq] at h1
      have hvw' : G.Adj v w := by simpa using hvw
      apply htf {c (Classical.choose (hex w)), (v : V), (w : V)}
      rw [SimpleGraph.is3Clique_triple_iff]
      exact ⟨h1, h2, hvw'⟩
    have hRcol : (G.induce (R : Set V)).Colorable (k ^ r * kR) := by
      have := colorable_of_partGraph G R (part G ρs L) kR hRc
      simpa [Fintype.card_fun, Fintype.card_fin] using this
    have hcov : ∀ v, v ∈ U ∨ v ∈ R ∨ v ∈ Bad := by
      intro v
      by_cases h1 : v ∈ U
      · left; exact h1
      · by_cases h2 : v ∈ R
        · right; left; exact h2
        · right; right
          have hvE : v ∈ Exc := by
            by_contra hE; exact h2 (mem_filter.2 ⟨mem_univ _, h1, hE⟩)
          exact mem_filter.2 ⟨mem_univ _, h1, hvE⟩
    exact colorable_three_parts G U R Bad hcov t (k ^ r * kR) kB hUcol hRcol hBc


/-- the mid bands of disjoint windows add up to at most r deg(v) -/
lemma window_sum (Z : ℕ → ℝ) (hZ : Antitone Z) (J : ℕ) {r : ℕ}
    (ρs : Fin r → (V ≃ Fin (Fintype.card V))) (v : V) :
    ∑ j ∈ Finset.range J, ((MidS G ρs v (Z (j + 1)) (Z j)).card : ℝ) ≤ r * G.degree v := by
  set band : Fin r → ℕ → Finset V := fun i j => (G.neighborFinset v).filter
    (fun w => Z (j + 1) ≤ (blockMeet G (ρs i) v w : ℝ) ∧ (blockMeet G (ρs i) v w : ℝ) < Z j) with hband
  have hsub : ∀ j, MidS G ρs v (Z (j + 1)) (Z j) ⊆ (univ : Finset (Fin r)).biUnion (fun i => band i j) := by
    intro j w hw
    simp only [MidS, mem_filter] at hw
    obtain ⟨hwN, hlt, i, hi⟩ := hw
    rw [mem_biUnion]
    exact ⟨i, mem_univ _, mem_filter.2 ⟨hwN, hi, hlt i⟩⟩
  have h1 : ∀ j, ((MidS G ρs v (Z (j + 1)) (Z j)).card : ℝ) ≤ ∑ i, ((band i j).card : ℝ) := by
    intro j
    have := (card_le_card (hsub j)).trans card_biUnion_le
    exact_mod_cast this
  have h2 : ∀ i, ∑ j ∈ Finset.range J, ((band i j).card : ℝ) ≤ G.degree v := by
    intro i
    have hdisj : ((Finset.range J).biUnion (fun j => band i j)).card
        = ∑ j ∈ Finset.range J, (band i j).card := by
      apply card_biUnion
      intro j1 _ j2 _ hj
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw1 hw2
      simp only [hband, mem_filter] at hw1 hw2
      rcases lt_or_gt_of_ne hj with h | h
      · have : Z j2 ≤ Z (j1 + 1) := hZ (by omega)
        linarith [hw1.2.1, hw2.2.2]
      · have : Z j1 ≤ Z (j2 + 1) := hZ (by omega)
        linarith [hw2.2.1, hw1.2.2]
    have hsub2 : (Finset.range J).biUnion (fun j => band i j) ⊆ G.neighborFinset v := by
      intro w hw; obtain ⟨j, _, hw⟩ := mem_biUnion.1 hw; exact (mem_filter.1 hw).1
    have := card_le_card hsub2
    rw [hdisj, SimpleGraph.card_neighborFinset_eq_degree] at this
    exact_mod_cast this
  calc ∑ j ∈ Finset.range J, ((MidS G ρs v (Z (j + 1)) (Z j)).card : ℝ)
      ≤ ∑ j ∈ Finset.range J, ∑ i, ((band i j).card : ℝ) := Finset.sum_le_sum (fun j _ => h1 j)
    _ = ∑ i, ∑ j ∈ Finset.range J, ((band i j).card : ℝ) := Finset.sum_comm
    _ ≤ ∑ i : Fin r, (G.degree v : ℝ) := Finset.sum_le_sum (fun i _ => h2 i)
    _ = r * G.degree v := by rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- WINDOW PIGEONHOLE: some window has small total mid mass (averaged over the orders) -/
lemma window_pigeonhole (Z : ℕ → ℝ) (hZ : Antitone Z) (J : ℕ) (hJ : 1 ≤ J) (r : ℕ) (Δ : ℝ)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    ∃ j ∈ Finset.range J, ∑ ρs : Fin r → (V ≃ Fin (Fintype.card V)),
        ∑ v, ((MidS G ρs v (Z (j + 1)) (Z j)).card : ℝ)
      ≤ (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) ^ r * (r * (Fintype.card V * Δ) / J) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hcardρ : ((Fintype.card (Fin r → (V ≃ Fin (Fintype.card V))) : ℕ) : ℝ)
      = (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) ^ r := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (by omega))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ∑ j ∈ Finset.range J, ∑ ρs : Fin r → (V ≃ Fin (Fintype.card V)),
        ∑ v, ((MidS G ρs v (Z (j + 1)) (Z j)).card : ℝ)
      = ∑ ρs : Fin r → (V ≃ Fin (Fintype.card V)), ∑ v,
          ∑ j ∈ Finset.range J, ((MidS G ρs v (Z (j + 1)) (Z j)).card : ℝ) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ρs _; exact Finset.sum_comm
    _ ≤ ∑ ρs : Fin r → (V ≃ Fin (Fintype.card V)), ∑ v : V, (r : ℝ) * Δ := by
        apply Finset.sum_le_sum; intro ρs _; apply Finset.sum_le_sum; intro v _
        exact (window_sum G Z hZ J ρs v).trans
          (mul_le_mul_of_nonneg_left (hdeg v) (Nat.cast_nonneg r))
    _ = (J : ℝ) * ((Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) ^ r
          * (r * (Fintype.card V * Δ) / J)) := by
        rw [Finset.sum_const, Finset.sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul,
          hcardρ]
        field_simp

end Thm3Struct
end OMA.Erdos1013Opus

namespace OMA.Erdos1013Opus
open Finset

section Thm3Explicit
variable {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- THEOREM 3, explicit finite form with Molloy (KM) and Davies-Illingworth (KD) as black boxes. -/
theorem thm3_explicit [Nonempty V] (htf : G.CliqueFree 3) (t : ℕ) (ht : 1 ≤ t) (Δ : ℝ)
    (hΔ0 : 0 < Δ) (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) (hΔ : ((t : ℝ) + 1) * Δ ≤ Fintype.card V)
    (r k : ℕ) (hk : 1 ≤ k) (T₁ T₂ M₀ : ℝ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₂Δ : T₂ ≤ Δ)
    (hM₀ : 0 < M₀) (Zs : ℝ) (hZs0 : 0 ≤ Zs) (hZsb : Zs ≤ T₂ / (T₂ + Δ) * M₀ / 2)
    (lam dev a₂ : ℝ) (hlam : 0 < lam) (hdev : 0 < dev) (ha₂ : 0 < a₂) (Mmid : ℝ)
    (hmid : ∑ ρs : Fin r → (V ≃ Fin (Fintype.card V)),
        ∑ v, ((MidS G ρs v Zs (T₂ / (T₂ + Δ) * M₀ / 2)).card : ℝ)
        ≤ (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) ^ r * Mmid)
    (KM KD : ℕ → ℕ)
    (hKM : ∀ (D : ℕ) {W : Type uV} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.CliqueFree 3 → (∀ w, (Finset.univ.filter (H.Adj w)).card ≤ D) →
        H.Colorable (KM D))
    (hKD : ∀ (m : ℕ) {W : Type uV} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.CliqueFree 3 → Fintype.card W ≤ m → H.Colorable (KD m)) :
    G.Colorable (t + k ^ r * KM ⌊(Δ * (1 - Δ / Fintype.card V) ^ t + lam) / (k : ℝ) ^ r + dev + a₂⌋₊
      + KD ⌊t * (Δ ^ 2 + T₁ * Δ ^ 2 + T₂ * Δ ^ 2
               + (1 - T₂ / (T₂ + Δ) * (T₂ / 2) / (2 * Δ)) ^ r * Δ ^ 3
               + 2 * Δ ^ 5 * M₀ / (T₁ ^ 2 * T₂)) / lam ^ 2
          + (Fintype.card V * (r * (Δ / (T₂ / (T₂ + Δ) * M₀ / 2)) / k)
          + Mmid / ((k : ℝ) ^ r * a₂)
          + Fintype.card V * (Δ * (1 + r * Zs) / ((k : ℝ) ^ r * dev ^ 2)))⌋₊) := by
  obtain ⟨R, Bad, f, hdegR, hBad, hcol⟩ := thm3_struct G htf t ht Δ hΔ0 hdeg hΔ r k hk T₁ T₂ M₀
    hT₁ hT₂ hT₂Δ hM₀ Zs hZs0 hZsb lam dev a₂ hlam hdev ha₂ Mmid hmid
  apply hcol
  · apply hKM
    · exact partGraph_cliqueFree G htf R f
    · intro w; exact Nat.le_floor (hdegR w)
  · apply hKD
    · exact htf.comap ⟨SimpleGraph.Copy.induce G (Bad : Set V)⟩
    · have hc : Fintype.card ((Bad : Set V)) = Bad.card := by
        simp only [Finset.coe_sort_coe, Fintype.card_coe]
      rw [hc]; exact Nat.le_floor hBad

end Thm3Explicit
end OMA.Erdos1013Opus



namespace OMA.Erdos1013Opus
open Filter Finset

/-- the window thresholds: ζ₀ = z0, ζ_{j+1} = A / ⌈B4/ζ_j⌉^r -/
noncomputable def zetaSeq (z0 A B4 : ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => z0
  | j + 1 => A / ((⌈B4 / zetaSeq z0 A B4 r j⌉₊ : ℕ) : ℝ) ^ r

lemma zetaSeq_succ (z0 A B4 : ℝ) (r j : ℕ) :
    zetaSeq z0 A B4 r (j + 1) = A / ((⌈B4 / zetaSeq z0 A B4 r j⌉₊ : ℕ) : ℝ) ^ r := rfl

lemma zetaSeq_pos {z0 A B4 : ℝ} (hz : 0 < z0) (hA : 0 < A) (hB : 0 < B4) (r : ℕ) :
    ∀ j, 0 < zetaSeq z0 A B4 r j := by
  intro j
  induction j with
  | zero => exact hz
  | succ j ih =>
    rw [zetaSeq_succ]
    have : (0 : ℝ) < ((⌈B4 / zetaSeq z0 A B4 r j⌉₊ : ℕ) : ℝ) := by
      have h1 : 0 < B4 / zetaSeq z0 A B4 r j := div_pos hB ih
      exact_mod_cast Nat.ceil_pos.2 h1
    positivity

lemma zetaSeq_ceil_mul {z0 A B4 : ℝ} (hz : 0 < z0) (hA : 0 < A) (hB : 0 < B4) (r j : ℕ) :
    B4 ≤ ((⌈B4 / zetaSeq z0 A B4 r j⌉₊ : ℕ) : ℝ) * zetaSeq z0 A B4 r j := by
  have hz' := zetaSeq_pos hz hA hB r j
  have := Nat.le_ceil (B4 / zetaSeq z0 A B4 r j)
  rw [div_le_iff₀ hz'] at this
  exact this

lemma zetaSeq_ceil_ge_one {z0 A B4 : ℝ} (hz : 0 < z0) (hA : 0 < A) (hB : 0 < B4) (r j : ℕ) :
    1 ≤ ⌈B4 / zetaSeq z0 A B4 r j⌉₊ :=
  Nat.ceil_pos.2 (div_pos hB (zetaSeq_pos hz hA hB r j))

lemma zetaSeq_antitone {z0 A B4 : ℝ} (hz : 0 < z0) (hA : 0 < A) (hB : 0 < B4) (hAB : A ≤ B4)
    {r : ℕ} (hr : 1 ≤ r) : Antitone (zetaSeq z0 A B4 r) := by
  apply antitone_nat_of_succ_le
  intro j
  have hz' := zetaSeq_pos hz hA hB r j
  set k := ⌈B4 / zetaSeq z0 A B4 r j⌉₊ with hk
  have hk1 : 1 ≤ k := zetaSeq_ceil_ge_one hz hA hB r j
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkr : (k : ℝ) ≤ (k : ℝ) ^ r := by
    calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (k : ℝ) ^ r := pow_le_pow_right₀ hk1' hr
  have hkz : B4 ≤ (k : ℝ) * zetaSeq z0 A B4 r j := zetaSeq_ceil_mul hz hA hB r j
  rw [zetaSeq_succ, ← hk, div_le_iff₀ (by positivity)]
  have : A ≤ zetaSeq z0 A B4 r j * (k : ℝ) := by nlinarith
  nlinarith

end OMA.Erdos1013Opus

namespace OMA.Erdos1013Opus
open Filter Finset

set_option maxHeartbeats 8000000 in
/-- THEOREM 3, terminal asymptotic form (degree ≤ √(e/2) d), with Molloy's and Davies-Illingworth's
bounds as hypotheses in the exact form proved in the clone. NO codegree / smoothness hypothesis. -/
theorem thm3_assembly (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (Δ₀ N₀ : ℕ) (hΔ₀ : 3 ≤ Δ₀)
    (hKM : ∀ (D : ℕ) {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.CliqueFree 3 → (∀ w, (Finset.univ.filter (H.Adj w)).card ≤ D) →
        H.Colorable (Nat.ceil ((1 + γ / 8) * ((max D Δ₀ : ℕ) : ℝ) / Real.log ((max D Δ₀ : ℕ) : ℝ))))
    (hKD : ∀ (m : ℕ) {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.CliqueFree 3 → Fintype.card W ≤ m →
        H.Colorable ⌊(2 + 4 * (γ / 8)) * (if m < 16 then 0 else Real.sqrt ((m : ℝ) / Real.log m))
          + N₀⌋₊) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      (∀ v, (G.degree v : ℝ) ≤ Real.sqrt (Real.exp 1 / 2) * Real.sqrt (N * Real.log N)) →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ) * Real.sqrt (N / Real.log N) := by
  obtain ⟨ha, ha2, hainv, hae, hkappa⟩ := a_facts
  set a := Real.sqrt (Real.exp 1 / 2) with ha_def
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ha1 : 1 ≤ a := by nlinarith
  set δ := γ / 8 with hδ
  set γ' := γ / 32 with hγ'
  set c := γ ^ 2 / 256 with hc
  have hγ'0 : 0 < γ' := by positivity
  have hγ'1 : γ' ≤ 1 := by linarith
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc]; nlinarith
  -- constants
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = c * a * γ' ^ 2 / 4 := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  have hε₁a : ε₁ ≤ a := by
    rw [hε₁]
    have h1 : c * γ' ^ 2 ≤ 1 := by nlinarith
    nlinarith
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = ε₁ / (8 * a ^ 2) := ⟨_, rfl⟩
  have hs₀0 : 0 < s₀ := by rw [hs₀]; positivity
  have hs₀a : s₀ ≤ a := by
    rw [hs₀, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ℝ, β₀ = s₀ / (s₀ + a) := ⟨_, rfl⟩
  have hβ₀0 : 0 < β₀ := by rw [hβ₀]; positivity
  have hβ₀1 : β₀ ≤ 1 := by rw [hβ₀, div_le_one (by positivity)]; linarith
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℝ, q₀ = β₀ * (s₀ / 2) / (2 * a) := ⟨_, rfl⟩
  have hq₀0 : 0 < q₀ := by rw [hq₀]; positivity
  have hq₀1 : q₀ ≤ 1 := by
    rw [hq₀, div_le_one (by positivity)]; nlinarith
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌈Real.log (4 * a ^ 3 / ε₁) / q₀⌉₊ + 1 := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hrq : (1 - q₀) ^ r * a ^ 3 ≤ ε₁ / 4 := by
    have h1 : Real.log (4 * a ^ 3 / ε₁) / q₀ ≤ r := by
      rw [hr]; push_cast
      linarith [Nat.le_ceil (Real.log (4 * a ^ 3 / ε₁) / q₀)]
    have h2 : Real.log (4 * a ^ 3 / ε₁) ≤ r * q₀ := by rwa [div_le_iff₀ hq₀0] at h1
    have h3 : (1 - q₀) ^ r ≤ Real.exp (-(r * q₀)) := one_sub_pow_le_exp r hq₀0.le hq₀1
    have h4 : Real.exp (-(r * q₀)) ≤ ε₁ / (4 * a ^ 3) := by
      have e : Real.exp (-Real.log (4 * a ^ 3 / ε₁)) = ε₁ / (4 * a ^ 3) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      calc Real.exp (-(r * q₀)) ≤ Real.exp (-Real.log (4 * a ^ 3 / ε₁)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = ε₁ / (4 * a ^ 3) := e
    have h5 : (1 - q₀) ^ r ≤ ε₁ / (4 * a ^ 3) := h3.trans h4
    have ha3 : 0 < a ^ 3 := by positivity
    calc (1 - q₀) ^ r * a ^ 3 ≤ ε₁ / (4 * a ^ 3) * a ^ 3 := mul_le_mul_of_nonneg_right h5 ha3.le
      _ = ε₁ / 4 := by field_simp
  obtain ⟨ζ₀, hζ₀⟩ : ∃ ζ₀ : ℝ, ζ₀ = ε₁ * β₀ * s₀ ^ 3 / (16 * a ^ 5) := ⟨_, rfl⟩
  have hζ₀0 : 0 < ζ₀ := by rw [hζ₀]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = c * γ' ^ 2 / (8 * a * r) := ⟨_, rfl⟩
  obtain ⟨B4, hB4⟩ : ∃ B4 : ℝ, B4 = 4 * r * a / c := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB40 : 0 < B4 := by rw [hB4]; positivity
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have har : 1 ≤ a * r := one_le_mul_of_one_le_of_one_le ha1 hr1'
  have hAB : A ≤ B4 := by
    have h1 : A ≤ 1 := by
      rw [hA, div_le_one (by positivity)]
      have : c * γ' ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h2 : 1 ≤ B4 := by
      rw [hB4, le_div_iff₀ hc0]; nlinarith
    linarith
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℕ → ℝ, ζ = zetaSeq ζ₀ A B4 r := ⟨_, rfl⟩
  have hζpos : ∀ j, 0 < ζ j := by rw [hζ]; exact zetaSeq_pos hζ₀0 hA0 hB40 r
  have hζanti : Antitone ζ := by rw [hζ]; exact zetaSeq_antitone hζ₀0 hA0 hB40 hAB hr1
  have hζle : ∀ j, ζ j ≤ ζ₀ := by
    intro j
    have := hζanti (Nat.zero_le j)
    rw [hζ] at this ⊢; exact this
  obtain ⟨kf, hkf⟩ : ∃ kf : ℕ → ℕ, kf = fun j => ⌈B4 / ζ j⌉₊ := ⟨_, rfl⟩
  have hkf1 : ∀ j, 1 ≤ kf j := by
    intro j; rw [hkf]; exact Nat.ceil_pos.2 (div_pos hB40 (hζpos j))
  have hkfz : ∀ j, B4 ≤ (kf j : ℝ) * ζ j := by
    intro j; rw [hkf, hζ]; exact zetaSeq_ceil_mul hζ₀0 hA0 hB40 r j
  have hζsucc : ∀ j, ζ (j + 1) = A / ((kf j : ℕ) : ℝ) ^ r := by
    intro j; rw [hkf, hζ]; exact zetaSeq_succ ζ₀ A B4 r j
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈4 * r * a / (c * γ')⌉₊ + 1 := ⟨_, rfl⟩
  have hJ1 : 1 ≤ J := by omega
  have hJge : 4 * r * a / (c * γ') ≤ (J : ℝ) := by
    rw [hJ]; push_cast; linarith [Nat.le_ceil (4 * r * a / (c * γ'))]
  obtain ⟨Kmax, hKmax⟩ : ∃ Kmax : ℕ, Kmax = ∑ j ∈ Finset.range J, kf j ^ r := ⟨_, rfl⟩
  have hKj : ∀ j ∈ Finset.range J, kf j ^ r ≤ Kmax := by
    intro j hj; rw [hKmax]
    exact Finset.single_le_sum (f := fun j => kf j ^ r) (fun _ _ => Nat.zero_le _) hj
  have hKmax1 : 1 ≤ Kmax := by
    have := hKj 0 (Finset.mem_range.2 (by omega))
    have h1 : 1 ≤ kf 0 ^ r := Nat.one_le_pow _ _ (hkf1 0)
    omega
  have hKmax0 : (0 : ℝ) < Kmax := by exact_mod_cast hKmax1
  -- eventual conditions
  have hq := tendsto_q
  have hd := tendsto_d
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlog1p : 0 < Real.log (1 + γ') := Real.log_pos (by linarith)
  have hae0 : 0 < a / Real.exp 1 := div_pos ha he
  have hev : ∀ᶠ N : ℕ in atTop,
      2 * a ≤ Real.sqrt ((N : ℝ) / Real.log N) ∧
      2 * a / Real.log (1 + γ') ≤ Real.sqrt ((N : ℝ) / Real.log N) ∧
      ((Δ₀ : ℝ) * Kmax) / (a / Real.exp 1) ≤ Real.sqrt ((N : ℝ) * Real.log N) ∧
      2 * Real.log Kmax - 2 * Real.log (a / Real.exp 1) ≤ Real.log (Real.log (N : ℝ)) ∧
      4 * a ^ 2 / ε₁ ≤ Real.sqrt ((N : ℝ) * Real.log N) ∧
      16 / c ≤ (N : ℝ) ∧
      -2 * Real.log c ≤ Real.log (N : ℝ) ∧
      ((N₀ : ℝ) + Kmax + 2) / (γ / 8) ≤ Real.sqrt ((N : ℝ) / Real.log N) ∧
      (3 : ℝ) ≤ (N : ℝ) ∧
      8 * a * Kmax / (c * γ' ^ 2) ≤ Real.sqrt ((N : ℝ) * Real.log N) := by
    refine (hq.eventually_ge_atTop _).and ((hq.eventually_ge_atTop _).and
      ((hd.eventually_ge_atTop _).and ((hloglog.eventually_ge_atTop _).and
      ((hd.eventually_ge_atTop _).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and
      ((hlog.eventually_ge_atTop _).and ((hq.eventually_ge_atTop _).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and (hd.eventually_ge_atTop _)))))))))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hev
  refine ⟨N₁, fun N hN G _ htf hdeg => ?_⟩
  obtain ⟨E1, E2, E3, E4, E5, E6, E7, E8, E9, E10⟩ := hN₁ N hN
  set d := Real.sqrt ((N : ℝ) * Real.log N) with hd_def
  set q := Real.sqrt ((N : ℝ) / Real.log N) with hq_def
  have hN1 : (1 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hdq : d * q = N := dq_eq hN1
  have hdlog : d / Real.log N = q := d_div_log hN1
  have hd0 : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  -- the number of centres
  have hqa2 : (2 : ℝ) ≤ q / a := by rw [le_div_iff₀ ha]; linarith
  have hfl : 2 ≤ ⌊q / a⌋₊ := Nat.le_floor (by exact_mod_cast hqa2)
  set t := ⌊q / a⌋₊ - 1 with ht_def
  have ht1 : 1 ≤ t := by omega
  have htq : (t : ℝ) + 1 ≤ q / a := by
    have h1 : t + 1 = ⌊q / a⌋₊ := by omega
    have h2 : ((⌊q / a⌋₊ : ℕ) : ℝ) ≤ q / a := Nat.floor_le (by positivity)
    rw [← h1] at h2; push_cast at h2; exact h2
  have htlow : q / a - 2 ≤ (t : ℝ) := by
    have h1 : q / a < (⌊q / a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (t : ℝ) = (⌊q / a⌋₊ : ℝ) - 1 := by
      rw [ht_def, Nat.cast_sub (by omega)]; simp
    rw [h2]; linarith
  set Δ := a * d with hΔ_def
  have hΔ0 : 0 < Δ := mul_pos ha hd0
  have hcardN : (Fintype.card (Fin N) : ℝ) = N := by simp
  have hΔN : ((t : ℝ) + 1) * Δ ≤ Fintype.card (Fin N) := by
    rw [hcardN]
    calc ((t : ℝ) + 1) * Δ ≤ (q / a) * Δ := mul_le_mul_of_nonneg_right htq hΔ0.le
      _ = d * q := by rw [hΔ_def]; field_simp
      _ = N := hdq
  have hne : Nonempty (Fin N) := ⟨⟨0, by
    have : (3 : ℝ) ≤ N := E9
    have : 3 ≤ N := by exact_mod_cast this
    omega⟩⟩
  -- the window
  have hZanti : Antitone (fun j => ζ j * d) :=
    fun i j hij => mul_le_mul_of_nonneg_right (hζanti hij) hd0.le
  obtain ⟨j, hjJ, hjmid⟩ := window_pigeonhole G (fun j => ζ j * d) hZanti J hJ1 r Δ hdeg
  have hk1 := hkf1 j
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = 2 * (ζ j * d) / β₀ := ⟨_, rfl⟩
  have hM₀0 : 0 < M₀ := by rw [hM₀]; have := hζpos j; positivity
  have hZb : s₀ * d / (s₀ * d + Δ) * M₀ / 2 = ζ j * d := by
    rw [hM₀, hβ₀, hΔ_def]; field_simp
  have hmid' : ∑ ρs : Fin r → (Fin N ≃ Fin (Fintype.card (Fin N))),
        ∑ v, ((MidS G ρs v (ζ (j + 1) * d) (s₀ * d / (s₀ * d + Δ) * M₀ / 2)).card : ℝ)
        ≤ (Fintype.card (Fin N ≃ Fin (Fintype.card (Fin N))) : ℝ) ^ r
          * (r * (Fintype.card (Fin N) * Δ) / J) := by
    rw [hZb]; exact hjmid
  have hZsb : ζ (j + 1) * d ≤ s₀ * d / (s₀ * d + Δ) * M₀ / 2 := by
    rw [hZb]; exact mul_le_mul_of_nonneg_right (hζanti (Nat.le_succ j)) hd0.le
  have hK0 : (0 : ℝ) < ((kf j : ℕ) : ℝ) ^ r := by
    have : (0 : ℝ) < (kf j : ℝ) := by exact_mod_cast hk1
    positivity
  have hcol := thm3_explicit G htf t ht1 Δ hΔ0 hdeg hΔN r (kf j) hk1 (s₀ * d) (s₀ * d) M₀
    (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hs₀a hd0.le) hM₀0
    (ζ (j + 1) * d) (by have := hζpos (j + 1); positivity) hZsb (γ' * d)
    (γ' * d / ((kf j : ℕ) : ℝ) ^ r) (γ' * d / ((kf j : ℕ) : ℝ) ^ r)
    (by positivity) (by positivity) (by positivity) _ hmid' _ _ hKM hKD
  refine ⟨_, hcol, ?_⟩
  clear hcol
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((kf j : ℕ) : ℝ) ^ r := ⟨_, rfl⟩
  have hK0' : 0 < K := by rw [hK]; exact hK0
  have hKle : K ≤ Kmax := by
    rw [hK]; exact_mod_cast hKj j hjJ
  generalize hDp : (Δ * (1 - Δ / (Fintype.card (Fin N) : ℝ)) ^ t + γ' * d) / ((kf j : ℕ) : ℝ) ^ r
      + γ' * d / ((kf j : ℕ) : ℝ) ^ r + γ' * d / ((kf j : ℕ) : ℝ) ^ r = Dp
  generalize hD' : max ⌊Dp⌋₊ Δ₀ = D'
  generalize hEx : (t : ℝ) * (Δ ^ 2 + s₀ * d * Δ ^ 2 + s₀ * d * Δ ^ 2
      + (1 - s₀ * d / (s₀ * d + Δ) * (s₀ * d / 2) / (2 * Δ)) ^ r * Δ ^ 3
      + 2 * Δ ^ 5 * M₀ / ((s₀ * d) ^ 2 * (s₀ * d))) / (γ' * d) ^ 2
      + ((Fintype.card (Fin N) : ℝ) * ((r : ℝ) * (Δ / (s₀ * d / (s₀ * d + Δ) * M₀ / 2))
          / ((kf j : ℕ) : ℝ))
        + (r : ℝ) * ((Fintype.card (Fin N) : ℝ) * Δ) / (J : ℝ)
          / (((kf j : ℕ) : ℝ) ^ r * (γ' * d / ((kf j : ℕ) : ℝ) ^ r))
        + (Fintype.card (Fin N) : ℝ) * (Δ * (1 + (r : ℝ) * (ζ (j + 1) * d))
          / (((kf j : ℕ) : ℝ) ^ r * (γ' * d / ((kf j : ℕ) : ℝ) ^ r) ^ 2))) = Ex
  generalize hm : ⌊Ex⌋₊ = m
  -- the bound for B (as in Theorem 2)
  have hΔN' : Δ / (Fintype.card (Fin N) : ℝ) = a / q := by
    rw [hcardN, hΔ_def, ← hdq]; field_simp
  have haq0 : 0 ≤ a / q := by positivity
  have haq1 : a / q ≤ 1 := by rw [div_le_one hq0]; linarith
  have hexp : Real.exp (2 * a / q) ≤ 1 + γ' := by
    have h1 : 2 * a / q ≤ Real.log (1 + γ') := by
      rw [div_le_iff₀ hq0]
      rw [div_le_iff₀ hlog1p] at E2
      linarith
    calc Real.exp (2 * a / q) ≤ Real.exp (Real.log (1 + γ')) := Real.exp_le_exp.2 h1
      _ = 1 + γ' := Real.exp_log (by linarith)
  have hB : Δ * (1 - Δ / (Fintype.card (Fin N) : ℝ)) ^ t ≤ (a / Real.exp 1) * d * (1 + γ') := by
    rw [hΔN']
    have h1 := one_sub_pow_le_exp t haq0 haq1
    have h2 : -((t : ℝ) * (a / q)) ≤ -1 + 2 * a / q := by
      have : (q / a - 2) * (a / q) ≤ (t : ℝ) * (a / q) := mul_le_mul_of_nonneg_right htlow haq0
      have e1 : (q / a - 2) * (a / q) = 1 - 2 * a / q := by field_simp
      linarith
    have h3 : Real.exp (-((t : ℝ) * (a / q))) ≤ Real.exp (-1) * (1 + γ') := by
      calc Real.exp (-((t : ℝ) * (a / q))) ≤ Real.exp (-1 + 2 * a / q) := Real.exp_le_exp.2 h2
        _ = Real.exp (-1) * Real.exp (2 * a / q) := by rw [Real.exp_add]
        _ ≤ Real.exp (-1) * (1 + γ') := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    have h4 : (1 - a / q) ^ t ≤ Real.exp (-1) * (1 + γ') := le_trans h1 h3
    have h5 : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg]; ring
    calc Δ * (1 - a / q) ^ t ≤ Δ * (Real.exp (-1) * (1 + γ')) :=
          mul_le_mul_of_nonneg_left h4 hΔ0.le
      _ = (a / Real.exp 1) * d * (1 + γ') := by rw [h5, hΔ_def]; ring
  have hB0 : 0 ≤ Δ * (1 - Δ / (Fintype.card (Fin N) : ℝ)) ^ t := by
    rw [hΔN']; exact mul_nonneg hΔ0.le (pow_nonneg (by linarith) t)
  -- part degree
  obtain ⟨D1, hD1⟩ : ∃ D1 : ℝ, D1 = (a / Real.exp 1 + 4 * γ') * d := ⟨_, rfl⟩
  have hae1 : a / Real.exp 1 ≤ 1 := by linarith
  have hDp_le : Dp ≤ D1 / K := by
    rw [← hDp, ← hK, hD1]
    have e : (Δ * (1 - Δ / (Fintype.card (Fin N) : ℝ)) ^ t + γ' * d) / K + γ' * d / K + γ' * d / K
        = (Δ * (1 - Δ / (Fintype.card (Fin N) : ℝ)) ^ t + 3 * (γ' * d)) / K := by ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hK0'.le
    have h2 : (a / Real.exp 1) * (γ' * d) ≤ γ' * d := by
      have := mul_le_mul_of_nonneg_right hae1 (by positivity : (0 : ℝ) ≤ γ' * d); linarith
    have e1 : (a / Real.exp 1) * d * (1 + γ') = (a / Real.exp 1) * d + (a / Real.exp 1) * (γ' * d) := by
      ring
    have e2 : (a / Real.exp 1 + 4 * γ') * d = (a / Real.exp 1) * d + 4 * (γ' * d) := by ring
    linarith [hB]
  have hDp0 : 0 ≤ Dp := by rw [← hDp]; positivity
  have hD1ge : (a / Real.exp 1) * d ≤ D1 := by
    rw [hD1]; have : 0 ≤ 4 * γ' * d := by positivity
    have e2 : (a / Real.exp 1 + 4 * γ') * d = (a / Real.exp 1) * d + 4 * γ' * d := by ring
    linarith
  have hΔ₀le : (Δ₀ : ℝ) ≤ D1 / K := by
    have h1 : (Δ₀ : ℝ) * Kmax ≤ (a / Real.exp 1) * d := by
      rw [div_le_iff₀ hae0] at E3; linarith
    rw [le_div_iff₀ hK0']
    have h2 : (Δ₀ : ℝ) * K ≤ (Δ₀ : ℝ) * Kmax := mul_le_mul_of_nonneg_left hKle (Nat.cast_nonneg _)
    linarith
  have hD'le : (D' : ℝ) ≤ D1 / K := by
    rw [← hD', Nat.cast_max]
    apply max_le
    · exact le_trans (Nat.floor_le hDp0) hDp_le
    · exact hΔ₀le
  have hD'ge : Real.exp 1 ≤ (D' : ℝ) := by
    have : (Δ₀ : ℝ) ≤ D' := by rw [← hD']; exact_mod_cast le_max_right _ _
    have h3 : (3 : ℝ) ≤ Δ₀ := by exact_mod_cast hΔ₀
    linarith
  have hlogd : Real.log d = (Real.log N + Real.log (Real.log N)) / 2 := by
    rw [hd_def, Real.log_sqrt (by positivity), Real.log_mul (by positivity) hlogN.ne']
  have hlogD1 : Real.log N / 2 ≤ Real.log (D1 / K) := by
    have h1 : (a / Real.exp 1) * d / Kmax ≤ D1 / K := by
      calc (a / Real.exp 1) * d / Kmax ≤ (a / Real.exp 1) * d / K :=
            div_le_div_of_nonneg_left (by positivity) hK0' hKle
        _ ≤ D1 / K := div_le_div_of_nonneg_right hD1ge hK0'.le
    have h2 : Real.log ((a / Real.exp 1) * d / Kmax) ≤ Real.log (D1 / K) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) hKmax0.ne', Real.log_mul hae0.ne' hd0.ne', hlogd] at h2
    linarith
  have hKMbound : ((Nat.ceil ((1 + δ) * (D' : ℝ) / Real.log (D' : ℝ)) : ℕ) : ℝ)
      ≤ (1 + δ) * (2 * (a / Real.exp 1 + 4 * γ') * q / K) + 1 := by
    have hlogD' : 0 < Real.log (D' : ℝ) := by
      have : (1 : ℝ) < D' := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact Real.log_pos this
    have h1 : (D' : ℝ) / Real.log D' ≤ (D1 / K) / Real.log (D1 / K) := div_log_mono hD'ge hD'le
    have h2 : (D1 / K) / Real.log (D1 / K) ≤ 2 * (a / Real.exp 1 + 4 * γ') * q / K := by
      have hlD1 : 0 < Real.log (D1 / K) := by linarith
      rw [div_le_iff₀ hlD1]
      have e1 : D1 / K = (a / Real.exp 1 + 4 * γ') * (q * Real.log N) / K := by
        rw [hD1, ← hdlog]; field_simp
      have hk' : 0 ≤ (a / Real.exp 1 + 4 * γ') / K := by positivity
      have e2 : q * Real.log N ≤ 2 * q * Real.log (D1 / K) := by
        have := mul_le_mul_of_nonneg_left hlogD1 hq0.le
        linarith
      calc D1 / K = (a / Real.exp 1 + 4 * γ') / K * (q * Real.log N) := by rw [e1]; ring
        _ ≤ (a / Real.exp 1 + 4 * γ') / K * (2 * q * Real.log (D1 / K)) :=
            mul_le_mul_of_nonneg_left e2 hk'
        _ = 2 * (a / Real.exp 1 + 4 * γ') * q / K * Real.log (D1 / K) := by ring
    have h12 : (D' : ℝ) / Real.log D' ≤ 2 * (a / Real.exp 1 + 4 * γ') * q / K := le_trans h1 h2
    have hg8 : (0 : ℝ) ≤ 1 + δ := by positivity
    have h3 : (1 + δ) * (D' : ℝ) / Real.log (D' : ℝ)
        ≤ (1 + δ) * (2 * (a / Real.exp 1 + 4 * γ') * q / K) := by
      have e : (1 + δ) * (D' : ℝ) / Real.log (D' : ℝ) = (1 + δ) * ((D' : ℝ) / Real.log D') := by
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h12 hg8
    have h0 : (0 : ℝ) ≤ (1 + δ) * (D' : ℝ) / Real.log (D' : ℝ) := by
      apply div_nonneg (mul_nonneg hg8 (Nat.cast_nonneg _)) hlogD'.le
    have h4 := Nat.ceil_lt_add_one h0
    linarith
  have hKKM : K * ((Nat.ceil ((1 + δ) * (D' : ℝ) / Real.log (D' : ℝ)) : ℕ) : ℝ)
      ≤ (1 + δ) * (2 * (a / Real.exp 1 + 4 * γ') * q) + Kmax := by
    have := mul_le_mul_of_nonneg_left hKMbound hK0'.le
    have e : K * ((1 + δ) * (2 * (a / Real.exp 1 + 4 * γ') * q / K) + 1)
        = (1 + δ) * (2 * (a / Real.exp 1 + 4 * γ') * q) + K := by field_simp
    linarith
  -- exceptional count
  have hq0eq : s₀ * d / (s₀ * d + Δ) * (s₀ * d / 2) / (2 * Δ) = q₀ := by
    rw [hq₀, hβ₀, hΔ_def]; field_simp
  have hM1 : Δ ^ 2 ≤ ε₁ / 4 * d ^ 3 := by
    have h1 : a ^ 2 ≤ ε₁ / 4 * d := by rw [div_le_iff₀ hε₁0] at E5; linarith
    calc Δ ^ 2 = a ^ 2 * d ^ 2 := by rw [hΔ_def]; ring
      _ ≤ (ε₁ / 4 * d) * d ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε₁ / 4 * d ^ 3 := by ring
  have hM2 : s₀ * d * Δ ^ 2 + s₀ * d * Δ ^ 2 = ε₁ / 4 * d ^ 3 := by
    rw [hΔ_def, hs₀]; field_simp; ring
  have hM3 : (1 - q₀) ^ r * Δ ^ 3 ≤ ε₁ / 4 * d ^ 3 := by
    calc (1 - q₀) ^ r * Δ ^ 3 = ((1 - q₀) ^ r * a ^ 3) * d ^ 3 := by rw [hΔ_def]; ring
      _ ≤ ε₁ / 4 * d ^ 3 := mul_le_mul_of_nonneg_right hrq (by positivity)
  have hM4 : 2 * Δ ^ 5 * M₀ / ((s₀ * d) ^ 2 * (s₀ * d)) ≤ ε₁ / 4 * d ^ 3 := by
    have e : 2 * Δ ^ 5 * M₀ / ((s₀ * d) ^ 2 * (s₀ * d))
        = 4 * a ^ 5 * ζ j / (β₀ * s₀ ^ 3) * d ^ 3 := by
      rw [hΔ_def, hM₀]; field_simp; ring
    have e2 : ε₁ / 4 = 4 * a ^ 5 * ζ₀ / (β₀ * s₀ ^ 3) := by rw [hζ₀]; field_simp; ring
    rw [e, e2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := hζle j
    have h5 : 0 < 4 * a ^ 5 := by positivity
    exact mul_le_mul_of_nonneg_left this h5.le
  have hMkey : Δ ^ 2 + s₀ * d * Δ ^ 2 + s₀ * d * Δ ^ 2 + (1 - q₀) ^ r * Δ ^ 3
      + 2 * Δ ^ 5 * M₀ / ((s₀ * d) ^ 2 * (s₀ * d)) ≤ ε₁ * d ^ 3 := by linarith
  have hT1 : (t : ℝ) * (Δ ^ 2 + s₀ * d * Δ ^ 2 + s₀ * d * Δ ^ 2 + (1 - q₀) ^ r * Δ ^ 3
      + 2 * Δ ^ 5 * M₀ / ((s₀ * d) ^ 2 * (s₀ * d))) / (γ' * d) ^ 2 ≤ c * N / 4 := by
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have htq' : (t : ℝ) ≤ q / a := by linarith
    have h1 : (t : ℝ) * (Δ ^ 2 + s₀ * d * Δ ^ 2 + s₀ * d * Δ ^ 2 + (1 - q₀) ^ r * Δ ^ 3
        + 2 * Δ ^ 5 * M₀ / ((s₀ * d) ^ 2 * (s₀ * d))) ≤ (q / a) * (ε₁ * d ^ 3) :=
      (mul_le_mul_of_nonneg_left hMkey ht0).trans
        (mul_le_mul_of_nonneg_right htq' (by positivity))
    rw [div_le_iff₀ (by positivity)]
    have e : c * N / 4 * (γ' * d) ^ 2 = (q / a) * (ε₁ * d ^ 3) := by
      rw [hε₁, ← hdq]; field_simp
    linarith
  have hT2 : (Fintype.card (Fin N) : ℝ) * ((r : ℝ) * (Δ / (s₀ * d / (s₀ * d + Δ) * M₀ / 2))
      / ((kf j : ℕ) : ℝ)) ≤ c * N / 4 := by
    rw [hZb, hcardN]
    have hz := hζpos j
    have hk' : (0 : ℝ) < (kf j : ℝ) := by exact_mod_cast hk1
    have e : (r : ℝ) * (Δ / (ζ j * d)) / (kf j : ℝ) = r * a / ((kf j : ℝ) * ζ j) := by
      rw [hΔ_def]; field_simp
    rw [e]
    have h1 : (r : ℝ) * a / ((kf j : ℝ) * ζ j) ≤ r * a / B4 :=
      div_le_div_of_nonneg_left (by positivity) hB40 (hkfz j)
    have h2 : (r : ℝ) * a / B4 = c / 4 := by rw [hB4]; field_simp
    have hN0 : (0 : ℝ) ≤ N := by positivity
    calc (N : ℝ) * ((r : ℝ) * a / ((kf j : ℝ) * ζ j)) ≤ (N : ℝ) * ((r : ℝ) * a / B4) :=
          mul_le_mul_of_nonneg_left h1 hN0
      _ = c * N / 4 := by rw [h2]; ring
  have hT3 : (r : ℝ) * ((Fintype.card (Fin N) : ℝ) * Δ) / (J : ℝ)
      / (((kf j : ℕ) : ℝ) ^ r * (γ' * d / ((kf j : ℕ) : ℝ) ^ r)) ≤ c * N / 4 := by
    rw [hcardN]
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
    have e : (r : ℝ) * ((N : ℝ) * Δ) / (J : ℝ)
        / (((kf j : ℕ) : ℝ) ^ r * (γ' * d / ((kf j : ℕ) : ℝ) ^ r)) = r * a * N / (J * γ') := by
      rw [hΔ_def]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h1 : 4 * r * a ≤ c * γ' * J := by
      rw [div_le_iff₀ (by positivity)] at hJge; linarith
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 hN0
    have e : c * N / 4 * (J * γ') = (c * γ' * J * N) / 4 := by ring
    rw [e]
    linarith
  have hT4 : (Fintype.card (Fin N) : ℝ) * (Δ * (1 + (r : ℝ) * (ζ (j + 1) * d))
      / (((kf j : ℕ) : ℝ) ^ r * (γ' * d / ((kf j : ℕ) : ℝ) ^ r) ^ 2)) ≤ c * N / 4 := by
    rw [hcardN, hζsucc j, ← hK]
    have e : Δ * (1 + (r : ℝ) * (A / K * d)) / (K * (γ' * d / K) ^ 2)
        = a * K / (γ' ^ 2 * d) + a * r * A / γ' ^ 2 := by
      rw [hΔ_def]; field_simp
    rw [e]
    have h1 : a * K / (γ' ^ 2 * d) ≤ c / 8 := by
      rw [div_le_iff₀ (by positivity)]
      have h3 := E10
      rw [div_le_iff₀ (by positivity)] at h3
      have h2 : a * K ≤ a * Kmax := mul_le_mul_of_nonneg_left hKle ha.le
      have e : c / 8 * (γ' ^ 2 * d) = d * (c * γ' ^ 2) / 8 := by ring
      rw [e]
      linarith
    have h2 : a * r * A / γ' ^ 2 = c / 8 := by rw [hA]; field_simp
    have hN0 : (0 : ℝ) ≤ N := by positivity
    calc (N : ℝ) * (a * K / (γ' ^ 2 * d) + a * r * A / γ' ^ 2) ≤ (N : ℝ) * (c / 8 + c / 8) :=
          mul_le_mul_of_nonneg_left (by linarith) hN0
      _ = c * N / 4 := by ring
  have hExle : Ex ≤ c * N := by
    rw [← hEx, hq0eq]
    linarith [hT1, hT2, hT3, hT4]
  have hmle : (m : ℝ) ≤ c * N := by
    rw [← hm]
    have h1 : ⌊Ex⌋₊ ≤ ⌊c * N⌋₊ := Nat.floor_le_floor hExle
    have h2 : ((⌊c * N⌋₊ : ℕ) : ℝ) ≤ c * N := Nat.floor_le (by positivity)
    have h3 : ((⌊Ex⌋₊ : ℕ) : ℝ) ≤ ((⌊c * N⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hcN : 16 ≤ c * N := by rw [div_le_iff₀ hc0] at E6; linarith
  have hDF : (if m < 16 then (0 : ℝ) else Real.sqrt ((m : ℝ) / Real.log m)) ≤ (γ / 11) * q := by
    split_ifs with hm16
    · positivity
    · have hm16' : (16 : ℝ) ≤ m := by
        have h := not_lt.mp hm16
        have h2 : ((16 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h
        simpa using h2
      have he16 : Real.exp 1 ≤ (m : ℝ) := by linarith
      have h1 : (m : ℝ) / Real.log m ≤ (c * N) / Real.log (c * N) := div_log_mono he16 hmle
      have hlogcN : Real.log N / 2 ≤ Real.log (c * N) := by
        rw [Real.log_mul hc0.ne' (by positivity)]; linarith
      have hlogcN0 : 0 < Real.log (c * N) := by linarith
      have h2 : (c * N) / Real.log (c * N) ≤ (2 * c) * ((N : ℝ) / Real.log N) := by
        rw [div_le_iff₀ hlogcN0]
        have : (2 * c) * ((N : ℝ) / Real.log N) * Real.log (c * N)
            ≥ (2 * c) * ((N : ℝ) / Real.log N) * (Real.log N / 2) := by
          apply mul_le_mul_of_nonneg_left hlogcN (by positivity)
        have e : (2 * c) * ((N : ℝ) / Real.log N) * (Real.log N / 2) = c * N := by
          field_simp
        linarith
      have h3 : Real.sqrt ((m : ℝ) / Real.log m) ≤ Real.sqrt ((2 * c) * ((N : ℝ) / Real.log N)) :=
        Real.sqrt_le_sqrt (le_trans h1 h2)
      have h4 : Real.sqrt ((2 * c) * ((N : ℝ) / Real.log N)) = Real.sqrt (2 * c) * q := by
        rw [Real.sqrt_mul (by positivity)]
      have h5 : Real.sqrt (2 * c) ≤ γ / 11 := by
        rw [show γ / 11 = Real.sqrt ((γ / 11) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
        apply Real.sqrt_le_sqrt
        rw [hc]
        have e : (γ / 11) ^ 2 = γ ^ 2 / 121 := by ring
        rw [e]
        have := sq_nonneg γ
        linarith
      calc Real.sqrt ((m : ℝ) / Real.log m) ≤ Real.sqrt (2 * c) * q := by rw [← h4]; exact h3
        _ ≤ (γ / 11) * q := mul_le_mul_of_nonneg_right h5 hq0.le
  have hKDbound : ((⌊(2 + 4 * δ) * (if m < 16 then (0 : ℝ) else Real.sqrt ((m : ℝ) / Real.log m))
      + N₀⌋₊ : ℕ) : ℝ) ≤ (2 + 4 * δ) * ((γ / 11) * q) + N₀ := by
    have h0 : 0 ≤ (2 + 4 * δ) * (if m < 16 then (0 : ℝ) else Real.sqrt ((m : ℝ) / Real.log m))
        + N₀ := by
      apply add_nonneg _ (Nat.cast_nonneg _)
      apply mul_nonneg (by positivity)
      split_ifs <;> positivity
    have h1 := Nat.floor_le h0
    have h2 : (2 + 4 * δ) * (if m < 16 then (0 : ℝ) else Real.sqrt ((m : ℝ) / Real.log m))
        ≤ (2 + 4 * δ) * ((γ / 11) * q) := mul_le_mul_of_nonneg_left hDF (by positivity)
    linarith
  -- final count
  push_cast
  rw [← hK]
  have hkap : 2 * Real.sqrt (2 / Real.exp 1) = 1 / a + 2 * (a / Real.exp 1) := by
    rw [hkappa, show (2 : ℝ) / a = 1 / a + 1 / a by ring, hainv]; ring
  have ht' : (t : ℝ) ≤ q / a - 1 := by linarith
  have hδ8 : δ = γ / 8 := hδ
  have hγ32 : γ' = γ / 32 := hγ'
  have hN0K : (N₀ : ℝ) + Kmax ≤ (γ / 8) * q - 2 := by
    rw [div_le_iff₀ (by positivity)] at E8; linarith
  have hδq : 0 ≤ δ * q := by positivity
  have f1 : 2 * δ * (a / Real.exp 1) * q ≤ δ * q := by
    have h := mul_le_mul_of_nonneg_left (show 2 * (a / Real.exp 1) ≤ 1 by linarith) hδq
    calc 2 * δ * (a / Real.exp 1) * q = δ * q * (2 * (a / Real.exp 1)) := by ring
      _ ≤ δ * q * 1 := h
      _ = δ * q := by ring
  have f2 : 8 * γ' * (1 + δ) * q ≤ (9 / 32) * γ * q := by
    have hg : 0 ≤ (γ / 4) * q := by positivity
    have h1 : 1 + δ ≤ 9 / 8 := by rw [hδ8]; linarith
    calc 8 * γ' * (1 + δ) * q = ((γ / 4) * q) * (1 + δ) := by rw [hγ32]; ring
      _ ≤ ((γ / 4) * q) * (9 / 8) := mul_le_mul_of_nonneg_left h1 hg
      _ = (9 / 32) * γ * q := by ring
  have f3 : (2 + 4 * δ) * ((γ / 11) * q) ≤ (5 / 22) * γ * q := by
    have hg : 0 ≤ (γ / 11) * q := by positivity
    have h1 : 2 + 4 * δ ≤ 5 / 2 := by rw [hδ8]; linarith
    calc (2 + 4 * δ) * ((γ / 11) * q) ≤ (5 / 2) * ((γ / 11) * q) :=
          mul_le_mul_of_nonneg_right h1 hg
      _ = (5 / 22) * γ * q := by ring
  have e1 : (1 + δ) * (2 * (a / Real.exp 1 + 4 * γ') * q)
      = 2 * (a / Real.exp 1) * q + 2 * δ * (a / Real.exp 1) * q + 8 * γ' * (1 + δ) * q := by ring
  rw [hkap]
  have efin : (1 / a + 2 * (a / Real.exp 1) + γ) * q
      = (1 / a) * q + 2 * (a / Real.exp 1) * q + γ * q := by ring
  rw [efin]
  have hqa : q / a = (1 / a) * q := by ring
  have hdq' : δ * q = (γ / 8) * q := by rw [hδ8]
  have hγq : 0 ≤ γ * q := by positivity
  linarith [ht', hKKM, e1, f1, f2, hKDbound, f3, hN0K, hqa, hdq', hγq]

end OMA.Erdos1013Opus

namespace OMA.Erdos1013Opus
open Filter

set_option maxHeartbeats 1000000 in
/-- Removal phase + terminal theorem: Theorem 3 for ALL triangle-free graphs (no hypothesis). -/
theorem deg_assembly (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (DF : ℝ → ℝ)
    (hDF : ∀ x, DF x = Real.sqrt (x / Real.log x))
    (hmono : MonotoneOn DF (Set.Ici 16))
    (hmvt : ∀ (n : ℕ) (b : ℝ), 16 ≤ b → b < (n : ℝ) →
      ((n : ℝ) - b) * ((1 - 1 / Real.log b) / (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))))
        ≤ DF n - DF b)
    (N₀ : ℕ) (hDI : ∀ (n : ℕ) (H : SimpleGraph (Fin n)), H.CliqueFree 3 →
      ∃ k : ℕ, H.Colorable k ∧ (k : ℝ) ≤ 3 * (if n < 16 then 0 else DF n) + N₀)
    (hterm : ∀ γ₁ : ℝ, 0 < γ₁ → γ₁ ≤ 1 → ∃ N₁ : ℕ, ∀ N ≥ N₁,
      ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], G.CliqueFree 3 →
      (∀ v, (G.degree v : ℝ) ≤ Real.sqrt (Real.exp 1 / 2) * Real.sqrt (N * Real.log N)) →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ₁) * Real.sqrt (N / Real.log N)) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ) * Real.sqrt (N / Real.log N) := by
  obtain ⟨ha, ha2, hainv, hae, hkappa⟩ := a_facts
  set a := Real.sqrt (Real.exp 1 / 2) with ha_def
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hDF0 : ∀ x, 0 ≤ DF x := fun x => by rw [hDF]; exact Real.sqrt_nonneg _
  obtain ⟨N₁', hT⟩ := hterm (γ / 4) (by positivity) (by linarith)
  have hγ₁0 : 0 < γ / 4 := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (γ / 24) ^ 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ]; nlinarith
  have hsρ : Real.sqrt ρ = γ / 24 := by rw [hρ, Real.sqrt_sq (by positivity)]
  -- uniform largeness threshold for the graph size n
  have hlogn2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) / 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  have hevn : ∀ᶠ n : ℕ in atTop, 32 ≤ n ∧ N₁' ≤ n ∧
      2 * a ≤ Real.sqrt ((n : ℝ) / Real.log n) ∧ 1 + 2 / (a * (γ / 4)) ≤ Real.log ((n : ℝ) / 2) :=
    (eventually_ge_atTop 32).and ((eventually_ge_atTop N₁').and
      ((tendsto_q.eventually_ge_atTop _).and (hlogn2.eventually_ge_atTop _)))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hevn
  -- conditions on N
  have hlogN : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevN : ∀ᶠ N : ℕ in atTop, (M₀ : ℝ) / ρ ≤ (N : ℝ) ∧ 16 / ρ ≤ (N : ℝ) ∧
      -2 * Real.log ρ ≤ Real.log (N : ℝ) ∧ -2 * Real.log (2 * ρ) ≤ Real.log (N : ℝ) ∧
      (N₀ : ℝ) / (γ / 4) ≤ Real.sqrt ((N : ℝ) / Real.log N) ∧ (3 : ℝ) ≤ N :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((hlogN.eventually_ge_atTop _).and
      ((hlogN.eventually_ge_atTop _).and ((tendsto_q.eventually_ge_atTop _).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)))))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hevN
  refine ⟨N₁, fun N hN G _ htf => ?_⟩
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := hN₁ N hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) < N := by linarith
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hρN16 : 16 ≤ ρ * N := by rw [div_le_iff₀ hρ0] at F2; linarith
  have hρNM : (M₀ : ℝ) ≤ ρ * N := by rw [div_le_iff₀ hρ0] at F1; linarith
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = ⌈ρ * N⌉₊ := ⟨_, rfl⟩
  have hn₀ge : ρ * N ≤ (n₀ : ℝ) := by rw [hn₀]; exact Nat.le_ceil _
  have hn₀le : (n₀ : ℝ) < ρ * N + 1 := by rw [hn₀]; exact Nat.ceil_lt_add_one (by positivity)
  have hn₀16 : 16 ≤ n₀ := by
    have : (16 : ℝ) ≤ n₀ := by linarith
    exact_mod_cast this
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 * Real.sqrt (2 / Real.exp 1) + γ / 4 := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = 3 * DF (n₀ : ℝ) + N₀ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hB₀0 : 0 ≤ B₀ := by rw [hB₀]; have := hDF0 (n₀ : ℝ); positivity
  have hκa : 2 * Real.sqrt (2 / Real.exp 1) = 2 / a := hkappa
  have claim : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.CliqueFree 3 →
      ∃ k : ℕ, H.Colorable k ∧ (k : ℝ) ≤ L * (if n < 16 then 0 else DF n) + B₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H _ htfH
      have hDFn0 : 0 ≤ (if n < 16 then 0 else DF n) := by
        split_ifs
        · exact le_refl _
        · exact hDF0 _
      by_cases hsmall : n < n₀
      · obtain ⟨k, hk, hkle⟩ := hDI n H htfH
        refine ⟨k, hk, ?_⟩
        have h1 : 3 * (if n < 16 then 0 else DF n) ≤ 3 * DF (n₀ : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          split_ifs with h16
          · exact hDF0 _
          · apply hmono
            · simp only [Set.mem_Ici]; exact_mod_cast (not_lt.mp h16)
            · simp only [Set.mem_Ici]; exact_mod_cast hn₀16
            · exact_mod_cast hsmall.le
        have h2 : 0 ≤ L * (if n < 16 then 0 else DF n) := mul_nonneg hL0 hDFn0
        rw [hB₀]; linarith
      · have hn₀n : n₀ ≤ n := not_lt.1 hsmall
        have hnM : M₀ ≤ n := by
          have : (M₀ : ℝ) ≤ n := le_trans hρNM (le_trans hn₀ge (by exact_mod_cast hn₀n))
          exact_mod_cast this
        obtain ⟨h32, hN1'n, hq2a, hlog2⟩ := hM₀ n hnM
        have hn16 : ¬ n < 16 := by omega
        rw [if_neg hn16]
        have hnr : (32 : ℝ) ≤ n := by exact_mod_cast h32
        have hn1 : (1 : ℝ) < n := by linarith
        have hln : 0 < Real.log (n : ℝ) := Real.log_pos hn1
        have hdn0 : 0 < Real.sqrt ((n : ℝ) * Real.log n) := Real.sqrt_pos.2 (by positivity)
        have hqn0 : 0 < Real.sqrt ((n : ℝ) / Real.log n) := Real.sqrt_pos.2 (by positivity)
        have hdqn := dq_eq hn1
        by_cases hdeg : ∀ v, (H.degree v : ℝ) ≤ a * Real.sqrt ((n : ℝ) * Real.log n)
        · obtain ⟨k, hk, hkle⟩ := hT n hN1'n H htfH hdeg
          refine ⟨k, hk, ?_⟩
          rw [← hDF n, ← hL] at hkle
          linarith
        · push Not at hdeg
          obtain ⟨v, hv⟩ := hdeg
          have hmdeg : (Finset.univ.filter (H.Adj v)).card = H.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
          set m := (Finset.univ.filter (H.Adj v)).card with hm_def
          obtain ⟨G', inst', htf', -, hlift⟩ := remove_nbhd_codeg H htfH v (n : ℝ)
            (fun u w _ => by
              have h1 := Finset.card_le_univ ((H.neighborFinset u) ∩ H.neighborFinset w)
              rw [Fintype.card_fin] at h1
              exact_mod_cast h1)
          have hmr : a * Real.sqrt ((n : ℝ) * Real.log n) < (m : ℝ) := by rw [hmdeg]; exact hv
          have had : a * Real.sqrt ((n : ℝ) * Real.log n) ≤ (n : ℝ) / 2 := by
            have h := mul_le_mul_of_nonneg_right hq2a hdn0.le
            have hqd : Real.sqrt ((n : ℝ) / Real.log n) * Real.sqrt ((n : ℝ) * Real.log n) = n := by
              rw [mul_comm]; exact hdqn
            linarith
          have hm_pos : 0 < m := by
            have : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hmr
            exact_mod_cast this
          have hm_le : m ≤ n := by
            simpa [m] using Finset.card_le_univ (Finset.univ.filter (H.Adj v))
          have hlt : n - m < n := Nat.sub_lt (by omega) hm_pos
          obtain ⟨k', hk', hk'le⟩ := @ih (n - m) hlt G' inst' htf'
          refine ⟨k' + 1, hlift k' hk', ?_⟩
          obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (n : ℝ) - a * Real.sqrt ((n : ℝ) * Real.log n) := ⟨_, rfl⟩
          have hb16 : 16 ≤ b := by rw [hb]; linarith
          have hbn : b < (n : ℝ) := by rw [hb]; have := mul_pos ha hdn0; linarith
          have hnmb : ((n - m : ℕ) : ℝ) < b := by
            rw [Nat.cast_sub hm_le, hb]; linarith
          have hg_le : (if n - m < 16 then (0 : ℝ) else DF ((n - m : ℕ) : ℝ)) ≤ DF b := by
            split_ifs with h16
            · exact hDF0 _
            · apply hmono
              · simp only [Set.mem_Ici]; exact_mod_cast (not_lt.mp h16)
              · simp only [Set.mem_Ici]; exact hb16
              · exact hnmb.le
          have hmv := hmvt n b hb16 hbn
          have hnb : (n : ℝ) - b = a * Real.sqrt ((n : ℝ) * Real.log n) := by rw [hb]; ring
          rw [hnb] at hmv
          have hmv' : (a / 2) * (1 - 1 / Real.log b) ≤ DF n - DF b := by
            have e : a * Real.sqrt ((n : ℝ) * Real.log n) * ((1 - 1 / Real.log b) /
                (2 * Real.sqrt ((n : ℝ) * Real.log n))) = (a / 2) * (1 - 1 / Real.log b) := by
              field_simp
            linarith
          have hlogb : Real.log ((n : ℝ) / 2) ≤ Real.log b :=
            Real.log_le_log (by positivity) (by rw [hb]; linarith)
          have hag : 0 < a * (γ / 4) := by positivity
          have hlb : 1 + 2 / (a * (γ / 4)) ≤ Real.log b := le_trans hlog2 hlogb
          have hlb0 : 0 < Real.log b := by
            have : 0 < 2 / (a * (γ / 4)) := by positivity
            linarith
          have hx : 1 / Real.log b ≤ (a * (γ / 4)) / (a * (γ / 4) + 2) := by
            rw [div_le_div_iff₀ hlb0 (by positivity)]
            have e : 1 + 2 / (a * (γ / 4)) = (a * (γ / 4) + 2) / (a * (γ / 4)) := by field_simp
            rw [e, div_le_iff₀ hag] at hlb
            linarith
          have hstep : 1 ≤ L * (DF n - DF b) := by
            have h1 : L * ((a / 2) * (1 - 1 / Real.log b)) ≤ L * (DF n - DF b) :=
              mul_le_mul_of_nonneg_left hmv' hL0
            have h2 : 1 ≤ L * ((a / 2) * (1 - 1 / Real.log b)) := by
              rw [hL, hκa]
              have hy : (2 / a + γ / 4) * (a / 2) = 1 + a * (γ / 4) / 2 := by
                field_simp <;> ring
              have hz : 1 - (a * (γ / 4)) / (a * (γ / 4) + 2) = 2 / (a * (γ / 4) + 2) := by
                field_simp <;> ring
              have hw : (1 + a * (γ / 4) / 2) * (2 / (a * (γ / 4) + 2)) = 1 := by
                field_simp <;> ring
              have hpos : 0 ≤ 1 + a * (γ / 4) / 2 := by positivity
              calc (1 : ℝ) = (1 + a * (γ / 4) / 2) * (1 - (a * (γ / 4)) / (a * (γ / 4) + 2)) := by
                    rw [hz, hw]
                _ ≤ (1 + a * (γ / 4) / 2) * (1 - 1 / Real.log b) := by
                    apply mul_le_mul_of_nonneg_left _ hpos; linarith
                _ = (2 / a + γ / 4) * ((a / 2) * (1 - 1 / Real.log b)) := by rw [← hy]; ring
            linarith
          have hcast : ((k' + 1 : ℕ) : ℝ) = (k' : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          have h3 : L * (if n - m < 16 then (0 : ℝ) else DF ((n - m : ℕ) : ℝ)) ≤ L * DF b :=
            mul_le_mul_of_nonneg_left hg_le hL0
          linarith
  obtain ⟨k, hk, hkle⟩ := claim N G htf
  refine ⟨k, hk, ?_⟩
  have hN16 : ¬ N < 16 := by
    have : (16 : ℝ) ≤ N := by
      have : ρ * N ≤ N := by nlinarith
      linarith
    have : 16 ≤ N := by exact_mod_cast this
    omega
  rw [if_neg hN16] at hkle
  -- bound B₀
  have hq := Real.sqrt_pos.2 (show (0 : ℝ) < N / Real.log N by positivity)
  have hDFn₀ : DF (n₀ : ℝ) ≤ (γ / 12) * Real.sqrt ((N : ℝ) / Real.log N) := by
    have h2ρ : (n₀ : ℝ) ≤ 2 * ρ * N := by linarith
    have h1 : DF (n₀ : ℝ) ≤ DF (2 * ρ * N) := by
      apply hmono
      · simp only [Set.mem_Ici]; exact_mod_cast hn₀16
      · simp only [Set.mem_Ici]; linarith
      · exact h2ρ
    have hlog2ρ : Real.log N / 2 ≤ Real.log (2 * ρ * N) := by
      rw [Real.log_mul (by positivity) hNpos.ne']; linarith
    have hl2 : 0 < Real.log (2 * ρ * N) := by linarith
    have h2 : DF (2 * ρ * N) ≤ Real.sqrt ((4 * ρ) * ((N : ℝ) / Real.log N)) := by
      rw [hDF]
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ hl2]
      have : (4 * ρ) * ((N : ℝ) / Real.log N) * (Real.log N / 2) = 2 * ρ * N := by field_simp; ring
      have h0 : 0 ≤ (4 * ρ) * ((N : ℝ) / Real.log N) := by positivity
      nlinarith
    have h3 : Real.sqrt ((4 * ρ) * ((N : ℝ) / Real.log N))
        = 2 * Real.sqrt ρ * Real.sqrt ((N : ℝ) / Real.log N) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [h3, hsρ] at h2
    have : 2 * (γ / 24) * Real.sqrt ((N : ℝ) / Real.log N)
        = (γ / 12) * Real.sqrt ((N : ℝ) / Real.log N) := by ring
    linarith
  have hN0 : (N₀ : ℝ) ≤ (γ / 4) * Real.sqrt ((N : ℝ) / Real.log N) := by
    rw [div_le_iff₀ (by positivity)] at F5; linarith
  rw [hL, hB₀] at hkle
  rw [← hDF (N : ℝ)] at hDFn₀ hN0 ⊢
  have h3 : 3 * DF (n₀ : ℝ) ≤ (γ / 4) * DF (N : ℝ) := by linarith
  have hDFN : 0 ≤ DF (N : ℝ) := hDF0 _
  have e1 : (2 * Real.sqrt (2 / Real.exp 1) + γ / 4) * DF (N : ℝ)
      = 2 * Real.sqrt (2 / Real.exp 1) * DF (N : ℝ) + (γ / 4) * DF (N : ℝ) := by ring
  have e2 : (2 * Real.sqrt (2 / Real.exp 1) + γ) * DF (N : ℝ)
      = 2 * Real.sqrt (2 / Real.exp 1) * DF (N : ℝ) + γ * DF (N : ℝ) := by ring
  have hγD : 0 ≤ γ * DF (N : ℝ) := mul_nonneg hγ.le hDFN
  rw [e2]
  linarith


end OMA.Erdos1013Opus


namespace Erdos1104Upper
open OMA.Erdos1013Opus

/-- THEOREM 3 (terminal form), fully formal: every triangle-free graph on N vertices with maximum
degree ≤ √(e/2)·√(N log N) has chromatic number ≤ (2√(2/e) + γ) √(N / log N) for N large.
No codegree or 4-cycle hypothesis (MinHash neighbour-pivot partition + key lemma). -/
theorem thm3_terminal (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      (∀ v, (G.degree v : ℝ) ≤ Real.sqrt (Real.exp 1 / 2) * Real.sqrt (N * Real.log N)) →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ) * Real.sqrt (N / Real.log N) := by
  obtain ⟨Δ₀, hM⟩ := molloy_blackbox (γ / 8) (by positivity) (by linarith)
  obtain ⟨N₀, hD⟩ := di_blackbox (γ / 8) (by positivity) (by linarith)
  exact thm3_assembly γ hγ hγ1 (max Δ₀ 3) N₀ (le_max_right _ _)
    (fun D W _ _ H _ htf hdeg => hM (max Δ₀ 3) (le_max_left _ _) D H htf hdeg)
    (fun m W _ _ H _ htf hcard => by
      have := hD m H htf hcard
      simpa [diFun] using this)

/-- THEOREM 3 (fully formal). For every γ ∈ (0,1], for all large N, EVERY triangle-free graph on
N vertices has chromatic number at most (2√(2/e) + γ) √(N / log N).
(2√(2/e) = 1.7155...; Davies-Illingworth: 2 + o(1).) -/
theorem thm3_chi_bound (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.CliqueFree 3 →
      ∃ k : ℕ, G.Colorable k ∧
        (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + γ) * Real.sqrt (N / Real.log N) := by
  obtain ⟨N₀, -, hN₀⟩ := di_induction (1 / 4) (by norm_num) (by norm_num)
  refine deg_assembly γ hγ hγ1 diFun (fun x => rfl) diFun_monotoneOn
    (fun n b hb hbn => diFun_mvt_diff hb hbn) N₀ ?_ (fun γ₁ h0 h1 => thm3_terminal γ₁ h0 h1)
  intro n H htf
  obtain ⟨k, hk, hkle⟩ := hN₀ n H htf
  refine ⟨k, hk, ?_⟩
  have : (2 + 4 * (1 / 4 : ℝ)) = 3 := by norm_num
  rw [this] at hkle
  exact hkle

end Erdos1104Upper

namespace OMA.Erdos1013Opus
open Filter

/-- Theorem 3 in the form of hypothesis H1 of the h_3 reduction, with 2 replaced by 2√(2/e). -/
theorem h3_sup_bound : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ((sSup {χ : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = χ} : ℕ) : ℝ)
      ≤ (2 * Real.sqrt (2 / Real.exp 1) + ε) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Erdos1104Upper.thm3_chi_bound (min ε 1) (lt_min hε one_pos)
    (min_le_right _ _)
  filter_upwards [eventually_ge_atTop (max N₁ 2)] with n hn
  have hnN : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hq : Real.sqrt ((n : ℝ) / Real.log n) = Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) :=
    Real.sqrt_div hnpos.le _
  set K := Nat.floor ((2 * Real.sqrt (2 / Real.exp 1) + ε) * Real.sqrt (n : ℝ)
    / Real.sqrt (Real.log (n : ℝ)))
  have hK_le : (K : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + ε) * Real.sqrt (n : ℝ)
      / Real.sqrt (Real.log (n : ℝ)) := Nat.floor_le (by positivity)
  have hsup_le : (sSup {χ : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      G.chromaticNumber = χ} : ℕ) ≤ K := by
    refine csSup_le' ?_
    rintro χ ⟨G, htf, hchr⟩
    classical
    obtain ⟨k, hGcol, hk_le⟩ := hN₁ n hnN G htf
    have hk_bound : (k : ℝ) ≤ (2 * Real.sqrt (2 / Real.exp 1) + ε) * Real.sqrt (n : ℝ)
        / Real.sqrt (Real.log (n : ℝ)) := by
      rw [hq] at hk_le
      have hmin : min ε 1 ≤ ε := min_le_left _ _
      have hs : 0 ≤ Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by positivity
      rw [mul_div_assoc]
      nlinarith
    have hk_le_K : k ≤ K := Nat.le_floor hk_bound
    have hGcolK : G.Colorable K := hGcol.mono hk_le_K
    have hchr_le : G.chromaticNumber ≤ (K : ℕ∞) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hGcolK
    rw [hchr] at hchr_le
    exact_mod_cast hchr_le
  have hsup_leR : ((sSup {χ : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      G.chromaticNumber = χ} : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hsup_le
  exact hsup_leR.trans hK_le

/-- Inversion of k ≤ (C + δ) (n / log n)^(1/2), for any constant C > 0. -/
theorem inv_bound (C : ℝ) (hC : 0 < C) : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ n : ℕ, (k : ℝ) ≤ (C + δ) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) →
      (2 / C ^ 2 - ε) * (k : ℝ) ^ 2 * Real.log k ≤ n := by
  intro ε hε
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = min 1 (ε * C ^ 2 / 12) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact lt_min one_pos (by positivity)
  have hu1 : u ≤ 1 := by rw [hu]; exact min_le_left _ _
  have hu2 : u ≤ ε * C ^ 2 / 12 := by rw [hu]; exact min_le_right _ _
  refine ⟨C * u, by positivity, ?_⟩
  obtain ⟨ε₂, hε₂⟩ : ∃ ε₂ : ℝ, ε₂ = ε * C ^ 2 / 4 := ⟨_, rfl⟩
  have hε₂0 : 0 < ε₂ := by rw [hε₂]; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 2 * Real.log (C + C * u) - Real.log (Real.log 2) :=
    ⟨_, rfl⟩
  have tlog : Filter.Tendsto (fun k : ℕ => Real.log (k:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tlog.eventually_ge_atTop (max 0 (c0 / (2 * ε₂))),
    Filter.eventually_ge_atTop 1] with k h1 hk1 n hkn
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (k:ℝ) := ⟨_, rfl⟩
  rw [← hL] at h1 ⊢
  have hL0 : 0 ≤ L := le_trans (le_max_left _ _) h1
  have hLc : c0 / (2 * ε₂) ≤ L := le_trans (le_max_right _ _) h1
  have hc0L : c0 ≤ 2 * ε₂ * L := by
    rw [div_le_iff₀ (by positivity)] at hLc
    linarith
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hk2 : (0:ℝ) ≤ (k:ℝ) ^ 2 := by positivity
  have hC2 : 0 < C ^ 2 := by positivity
  by_cases hbig : 2 ≤ ε * C ^ 2
  · have hneg : 2 / C ^ 2 - ε ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hC2]; linarith
    have h0 : (2 / C ^ 2 - ε) * (k:ℝ) ^ 2 * L ≤ 0 := by
      have e1 : (2 / C ^ 2 - ε) * ((k:ℝ) ^ 2 * L) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg (mul_nonneg hk2 hL0)
      linarith
    exact h0.trans (Nat.cast_nonneg n)
  · have hsmall : ε * C ^ 2 < 2 := not_le.1 hbig
    by_cases hn : n ≤ 1
    · exfalso
      have hlog : Real.log (n:ℝ) ≤ 0 := by
        apply Real.log_nonpos (Nat.cast_nonneg n)
        exact_mod_cast hn
      rw [Real.sqrt_eq_zero_of_nonpos hlog, div_zero] at hkn
      linarith
    · have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      obtain ⟨ln, hln⟩ : ∃ ln, ln = Real.log (n:ℝ) := ⟨_, rfl⟩
      rw [← hln] at hkn
      have hlnpos : 0 < ln := by
        rw [hln]
        exact Real.log_pos (by linarith)
      have hln2 : Real.log 2 ≤ ln := by
        rw [hln]
        exact Real.log_le_log (by norm_num) hn2
      have hs : 0 < Real.sqrt ln := Real.sqrt_pos.2 hlnpos
      rw [le_div_iff₀ hs] at hkn
      have hA0 : 0 < C + C * u := by positivity
      have hsq : (k:ℝ) ^ 2 * ln ≤ (C + C * u) ^ 2 * n := by
        have e := pow_le_pow_left₀ (by positivity) hkn 2
        rwa [mul_pow, mul_pow, Real.sq_sqrt hlnpos.le, Real.sq_sqrt (Nat.cast_nonneg n)] at e
      have hApos : (0:ℝ) < (C + C * u) ^ 2 := by positivity
      have hnlow : (k:ℝ) ^ 2 * Real.log 2 / (C + C * u) ^ 2 ≤ n := by
        rw [div_le_iff₀ hApos]
        have e1 : (k:ℝ) ^ 2 * Real.log 2 ≤ (k:ℝ) ^ 2 * ln :=
          mul_le_mul_of_nonneg_left hln2 hk2
        linarith
      have hkpos : (0:ℝ) < k := by linarith
      have hlow_pos : (0:ℝ) < (k:ℝ) ^ 2 * Real.log 2 / (C + C * u) ^ 2 := by positivity
      have hlogn : 2 * L - c0 ≤ ln := by
        have e := Real.log_le_log hlow_pos hnlow
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) hl2.ne', Real.log_pow, Real.log_pow, ← hL, ← hln] at e
        push_cast at e
        rw [hc0]
        linarith
      have hln' : (2 - 2 * ε₂) * L ≤ ln := by linarith
      have e2 : (k:ℝ) ^ 2 * ((2 - 2 * ε₂) * L) ≤ (k:ℝ) ^ 2 * ln :=
        mul_le_mul_of_nonneg_left hln' hk2
      have hpoly : (2 / C ^ 2 - ε) * (C + C * u) ^ 2 ≤ 2 - 2 * ε₂ := by
        have e3 : (2 / C ^ 2 - ε) * (C + C * u) ^ 2 = (2 - ε * C ^ 2) * (1 + u) ^ 2 := by
          field_simp
        rw [e3, hε₂]
        have huu : u * u ≤ 1 * u := mul_le_mul_of_nonneg_right hu1 hu0.le
        have h1 : (1 + u) ^ 2 ≤ 1 + 3 * u := by
          calc (1 + u) ^ 2 = 1 + 2 * u + u * u := by ring
            _ ≤ 1 + 2 * u + 1 * u := by linarith
            _ = 1 + 3 * u := by ring
        have h2 : 0 ≤ 2 - ε * C ^ 2 := by linarith
        have h3 : (2 - ε * C ^ 2) * (1 + u) ^ 2 ≤ (2 - ε * C ^ 2) * (1 + 3 * u) :=
          mul_le_mul_of_nonneg_left h1 h2
        have h4 : 0 ≤ ε * C ^ 2 * (3 * u) := by positivity
        calc (2 - ε * C ^ 2) * (1 + u) ^ 2 ≤ (2 - ε * C ^ 2) * (1 + 3 * u) := h3
          _ = 2 - ε * C ^ 2 + 2 * (3 * u) - ε * C ^ 2 * (3 * u) := by ring
          _ ≤ 2 - ε * C ^ 2 + 6 * u := by linarith
          _ ≤ 2 - 2 * (ε * C ^ 2 / 4) := by linarith
      have hk2L : 0 ≤ (k:ℝ) ^ 2 * L := mul_nonneg hk2 hL0
      have e3 := mul_le_mul_of_nonneg_right hpoly hk2L
      have e4 : (C + C * u) ^ 2 * ((2 / C ^ 2 - ε) * (k:ℝ) ^ 2 * L) ≤ (C + C * u) ^ 2 * n := by
        calc (C + C * u) ^ 2 * ((2 / C ^ 2 - ε) * (k:ℝ) ^ 2 * L)
            = (2 / C ^ 2 - ε) * (C + C * u) ^ 2 * ((k:ℝ) ^ 2 * L) := by ring
          _ ≤ (2 - 2 * ε₂) * ((k:ℝ) ^ 2 * L) := e3
          _ = (k:ℝ) ^ 2 * ((2 - 2 * ε₂) * L) := by ring
          _ ≤ (k:ℝ) ^ 2 * ln := e2
          _ ≤ (C + C * u) ^ 2 * n := hsq
      exact le_of_mul_le_mul_left e4 hApos

/-- COROLLARY (fully formal): h₃(k) ≥ (e/4 - ε) k² log k for all large k, for every ε > 0.
This strengthens erdos_1013.variants.lower (constant 1/2) to e/4 = 0.6796.... -/
theorem h3_lower_e4 : ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    (Real.exp 1 / 4 - ε) * k ^ 2 * Real.log k ≤ (Erdos1013.h3 k : ℝ) := by
  intro ε hε
  have hκ0 : 0 < 2 * Real.sqrt (2 / Real.exp 1) := by positivity
  have hκ2 : 2 / (2 * Real.sqrt (2 / Real.exp 1)) ^ 2 = Real.exp 1 / 4 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  obtain ⟨δ, hδ, hk⟩ := inv_bound (2 * Real.sqrt (2 / Real.exp 1)) hκ0 ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h3_sup_bound δ hδ)
  filter_upwards [hk, eventually_ge_atTop (max N₀ 1)] with k hkn hkN
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hkN
  have hkN₀ : N₀ ≤ k := le_trans (le_max_left _ _) hkN
  obtain ⟨hle, hsup⟩ := OMA.msl_closed_H3 k hk1 (OMA.msl_closed_H2 k hk1)
  have hf := hN₀ (Erdos1013.h3 k) (le_trans hkN₀ hle)
  have hsup' : (k : ℝ) ≤ ((sSup {χ : ℕ | ∃ G : SimpleGraph (Fin (Erdos1013.h3 k)),
      G.CliqueFree 3 ∧ G.chromaticNumber = χ} : ℕ) : ℝ) := by exact_mod_cast hsup
  have := hkn (Erdos1013.h3 k) (hsup'.trans hf)
  rw [hκ2] at this
  exact this

/-- COROLLARY, equivalent form: for every constant c < e/4, h₃(k) ≥ c·k²·log k for all large k. -/
theorem h3_lower_e4' : ∀ c < Real.exp 1 / 4, ∀ᶠ k : ℕ in atTop,
    c * k ^ 2 * Real.log k ≤ (Erdos1013.h3 k : ℝ) := by
  intro c hc
  filter_upwards [h3_lower_e4 (Real.exp 1 / 4 - c) (by linarith)] with k hk
  calc c * (k : ℝ) ^ 2 * Real.log k
      = (Real.exp 1 / 4 - (Real.exp 1 / 4 - c)) * (k : ℝ) ^ 2 * Real.log k := by ring
    _ ≤ (Erdos1013.h3 k : ℝ) := hk

/-- Check of the form of the corollary: since e/4 ≥ 1/2, `h3_lower_e4` implies the upstream
statement `Erdos1013.erdos_1013.variants.lower` (constant 1/2) as it is stated there. -/
theorem variants_lower_of_h3_lower_e4 : type_of% @Erdos1013.erdos_1013.variants.lower := by
  intro ε hε
  filter_upwards [h3_lower_e4 ε hε] with k hk
  have he : (1 / 2 : ℝ) ≤ Real.exp 1 / 4 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hnn : 0 ≤ (k : ℝ) ^ 2 * Real.log k :=
    mul_nonneg (by positivity) (Real.log_natCast_nonneg k)
  calc (1 / 2 - ε) * (k : ℝ) ^ 2 * Real.log k = (1 / 2 - ε) * ((k : ℝ) ^ 2 * Real.log k) := by ring
    _ ≤ (Real.exp 1 / 4 - ε) * ((k : ℝ) ^ 2 * Real.log k) :=
        mul_le_mul_of_nonneg_right (by linarith) hnn
    _ = (Real.exp 1 / 4 - ε) * (k : ℝ) ^ 2 * Real.log k := by ring
    _ ≤ (Erdos1013.h3 k : ℝ) := hk

end OMA.Erdos1013Opus
