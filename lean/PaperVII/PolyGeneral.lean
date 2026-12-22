/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.PolyExplicit
import PaperVII.LogMain
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Theorem 1.1(1) and (3), and the `M(r)` forms

* `thr_exists`: for `0 < α < log₂(6/5)` the thresholds hold at some `u₀ > 0`. At `u = 0` they reduce to
  `x = 2^{−α} > 5/6`, using `(1/4)^α = x²` and `(1/8)^α = x³`; continuity in `u` does the rest.
* `polyDefect : PolyDefect` (**Theorem 1.1(1)**, no named hypothesis). It takes `c = R₀^{−α}`, where
  `R₀ ≥ 1/u₀`. The base `c t^α ≤ 1 ≤ 2t − ncrk` on `t ≤ R₀` comes from `ncrk ≤ 2t − 1`.
* `mmax_le_of_defect`, `deltaM_ge_of_mmax`, `mmaxPolyDefect`, `deltaQuarter`: the `M(r)` and `δ_M` forms
  (**Theorem 1.1(1)** for `M(r)`, and the `δ_M` claims of **Theorem 1.1(3)**).
* `mmaxQuarter`, `mmaxFifth`: **Theorem 1.1(2)** for `M(r)`.

`deltaQuarter` and `mmaxQuarter` take `M(5) ≤ 7` and `M(8) ≤ 13` as hypotheses; `deltaQuarter_final` and
`mmaxQuarter_final` (`Final.lean`) discharge them with `base5`, `base8` (`PaperIIIBase.lean`).
-/

open scoped BigOperators Matrix Topology
open Module TensorRanksII PaperIV PaperVI Filter

namespace PaperVII

variable {K : Type*} [Field K]

lemma alphaStar_lt_one : alphaStar < 1 := by
  rw [alphaStar, Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  norm_num

lemma half_rpow_gt {α : ℝ} (hα : α < alphaStar) : 5 / 6 < (1 / 2 : ℝ) ^ α := by
  have h2 : (2 : ℝ) ^ α < 6 / 5 := (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).mp hα
  have hpos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, lt_div_iff₀ hpos]
  linarith

/-- **The thresholds hold near `u = 0`** for every `0 < α < log₂(6/5)`. -/
theorem thr_exists {α : ℝ} (hα0 : 0 < α) (hα : α < alphaStar) : ∃ u₀ : ℝ, 0 < u₀ ∧ Thr α u₀ := by
  have hα1 : α < 1 := hα.trans alphaStar_lt_one
  set x := (1 / 2 : ℝ) ^ α with hxdef
  have hx : 5 / 6 < x := half_rpow_gt hα
  have hx1 : x < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα0
  have h4 : (1 / 4 : ℝ) ^ α = x * x := by
    rw [hxdef, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h8 : (1 / 8 : ℝ) ^ α = x * x * x := by
    rw [hxdef, ← Real.mul_rpow (by norm_num) (by norm_num), ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  -- continuity of the threshold functions at `0`
  have cA : ContinuousAt (fun u : ℝ => ((1 - u) / 2) ^ α) 0 :=
    ContinuousAt.rpow_const (f := fun u : ℝ => (1 - u) / 2) (by fun_prop) (Or.inr hα0.le)
  have cγ : ContinuousAt (fun u : ℝ => 1 - ((1 - u) / 2) ^ α) 0 := continuousAt_const.sub cA
  have cη : ContinuousAt (fun u : ℝ => (1 - ((1 - u) / 2) ^ α) ^ (1 / α)) 0 :=
    ContinuousAt.rpow_const (f := fun u : ℝ => 1 - ((1 - u) / 2) ^ α) cγ (Or.inr (by positivity))
  have cβ : ContinuousAt (fun u : ℝ => 1 / 4 - 3 / 4 * u) 0 := by fun_prop
  have cβu : ContinuousAt (fun u : ℝ => (1 / 4 - 3 / 4 * u) - u) 0 := by fun_prop
  have c3 : ContinuousAt (fun u : ℝ => 2 * ((1 / 4 - 3 / 4 * u) - (1 - ((1 - u) / 2) ^ α) ^ (1 / α) / 2) ^ α) 0 :=
    continuousAt_const.mul (ContinuousAt.rpow_const
      (f := fun u : ℝ => (1 / 4 - 3 / 4 * u) - (1 - ((1 - u) / 2) ^ α) ^ (1 / α) / 2)
      (cβ.sub (cη.div_const 2)) (Or.inr hα0.le))
  have c4 : ContinuousAt (fun u : ℝ => 4 + (1 - ((1 - u) / 2) ^ α) - 5 * (1 / 4 - 3 / 4 * u) ^ α -
      ((1 / 4 - 3 / 4 * u) - u) ^ α) 0 :=
    ((continuousAt_const.add cγ).sub (continuousAt_const.mul
      (ContinuousAt.rpow_const (f := fun u : ℝ => 1 / 4 - 3 / 4 * u) cβ (Or.inr hα0.le)))).sub
      (ContinuousAt.rpow_const (f := fun u : ℝ => (1 / 4 - 3 / 4 * u) - u) cβu (Or.inr hα0.le))
  -- values at `0`
  have hη0 : (1 - x) ^ (1 / α) ≤ 1 - x := by
    have := Real.rpow_le_rpow_of_exponent_ge (show 0 < 1 - x by linarith) (by linarith)
      (show (1 : ℝ) ≤ 1 / α by rw [le_div_iff₀ hα0]; linarith)
    rwa [Real.rpow_one] at this
  have hη00 : 0 ≤ (1 - x) ^ (1 / α) := Real.rpow_nonneg (by linarith) _
  have e1 : ∀ᶠ u in 𝓝 (0 : ℝ), u < 1 / 8 :=
    continuousAt_id.eventually_lt continuousAt_const (by norm_num)
  have e2 : ∀ᶠ u in 𝓝 (0 : ℝ), 3 / 2 * (1 - ((1 - u) / 2) ^ α) ^ (1 / α) < (1 / 4 - 3 / 4 * u) - u :=
    have c2 : ContinuousAt (fun u : ℝ => 3 / 2 * (1 - ((1 - u) / 2) ^ α) ^ (1 / α)) 0 :=
      continuousAt_const.mul cη
    c2.eventually_lt cβu (by
      show 3 / 2 * (1 - ((1 - (0:ℝ)) / 2) ^ α) ^ (1 / α) < (1 / 4 - 3 / 4 * (0:ℝ)) - 0
      simp only [sub_zero, mul_zero]
      rw [← hxdef]
      linarith)
  have e3 : ∀ᶠ u in 𝓝 (0 : ℝ),
      1 < 2 * ((1 / 4 - 3 / 4 * u) - (1 - ((1 - u) / 2) ^ α) ^ (1 / α) / 2) ^ α := by
    refine continuousAt_const.eventually_lt c3 ?_
    simp only [sub_zero, mul_zero]
    rw [← hxdef]
    have hbase : (1 / 8 : ℝ) ≤ 1 / 4 - (1 - x) ^ (1 / α) / 2 := by linarith
    have := Real.rpow_le_rpow (by norm_num) hbase hα0.le
    rw [h8] at this
    nlinarith
  have e4 : ∀ᶠ u in 𝓝 (0 : ℝ), 4 + (1 - ((1 - u) / 2) ^ α) - 5 * (1 / 4 - 3 / 4 * u) ^ α -
      ((1 / 4 - 3 / 4 * u) - u) ^ α < 0 := by
    refine c4.eventually_lt continuousAt_const ?_
    simp only [sub_zero, mul_zero]
    rw [← hxdef, h4]
    nlinarith
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.mp (e1.and (e2.and (e3.and e4)))
  have hd : dist (ε / 2) (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  obtain ⟨t1, t2, t3, t4⟩ := hP hd
  exact ⟨ε / 2, by positivity, t1, t2.le, t3, t4⟩

/-- The construction behind Theorem 1.1(1), recording `c ≤ 1`. -/
theorem polyDefect_aux {α : ℝ} (hα0 : 0 < α) (hα : α < alphaStar) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (K : Type) [Field K] [Infinite K], DefectBound K c α := by
  have hα1 : α < 1 := hα.trans alphaStar_lt_one
  obtain ⟨u₀, hu₀, hthr₀⟩ := thr_exists hα0 hα
  obtain ⟨R0, hR0⟩ := exists_nat_ge (1 / u₀)
  set R : ℕ := max R0 1 with hRdef
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (le_max_right R0 1)
  have hRu : 1 / (R : ℝ) ≤ u₀ := by
    rw [div_le_iff₀ (by linarith)]
    have : (1 / u₀ : ℝ) ≤ R := hR0.trans (by exact_mod_cast le_max_left R0 1)
    rw [div_le_iff₀ hu₀] at this
    linarith
  have hRα : (1 : ℝ) ≤ (R : ℝ) ^ α := Real.one_le_rpow hR1 hα0.le
  set c : ℝ := 1 / (R : ℝ) ^ α with hcdef
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hcdef, div_le_one (by positivity)]; exact hRα
  refine ⟨c, hc0, hc1, fun K _ _ m n _ _ L _ => ?_⟩
  refine defect_induction (K := K) hα0 hα1 hc0 hc1 R (fun m n _ _ L h1 h2 => ?_) (fun r u hr hu => ?_)
    (crk L) m n L rfl
  · -- base: `c t^α ≤ 1 ≤ 2t − ncrk`
    have hn := ncrk_le_two_mul_sub_one L h1
    have hn' : (ncrk L : ℝ) ≤ 2 * crk L - 1 := by
      have : ((2 * crk L - 1 : ℕ) : ℝ) = 2 * (crk L : ℝ) - 1 := by push_cast [show 1 ≤ 2 * crk L by omega]; ring
      rw [← this]; exact_mod_cast hn
    have ht : (crk L : ℝ) ^ α ≤ (R : ℝ) ^ α :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h2) hα0.le
    have hg : gF c α (crk L) ≤ 1 := by
      unfold gF
      rw [hcdef, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      exact ht
    linarith
  · -- thresholds: `u ≤ 1/R ≤ u₀`
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hrR : (R : ℝ) < r := by exact_mod_cast hr
    have hu0 : 0 ≤ u := by
      by_contra h; push Not at h
      have : u * (r : ℝ) < 0 := mul_neg_of_neg_of_pos h hr0
      have : 0 < c * (r : ℝ) ^ α := mul_pos hc0 (Real.rpow_pos_of_pos hr0 α)
      linarith
    have key : (r : ℝ) ^ α * R ≤ (R : ℝ) ^ α * r := by
      have hq : (1 : ℝ) ≤ r / R := by rw [le_div_iff₀ (by linarith)]; linarith
      have := Real.rpow_le_self_of_one_le hq hα1.le
      rw [Real.div_rpow hr0.le (by linarith), div_le_div_iff₀ (by positivity) (by linarith)] at this
      linarith
    have huR : u * R ≤ 1 := by
      have e : u * (r : ℝ) * (R : ℝ) ^ α = (r : ℝ) ^ α := by
        rw [← hu, hcdef]; field_simp
      have hpos : 0 < (R : ℝ) ^ α * r := by positivity
      by_contra h; push Not at h
      have : (R : ℝ) ^ α * r < u * R * ((R : ℝ) ^ α * r) := by nlinarith
      nlinarith
    have hu1 : u ≤ u₀ := by
      have : u ≤ 1 / (R : ℝ) := by rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    exact thr_mono hα0 hthr₀ hu0 hu1

/-- **Theorem 1.1(1)**: for every `0 < α < log₂(6/5)` there is `c > 0`, the same for all infinite fields, with
`ncrk L ≤ 2 crk L − c crk(L)^α`. No named hypothesis. -/
theorem polyDefect : PolyDefect := fun α hα0 hα => by
  obtain ⟨c, hc0, -, hc⟩ := polyDefect_aux hα0 hα
  exact ⟨c, hc0, hc⟩

/-- `M(r) ≤ 2r − c r^α` from the bound over every algebraically closed field. -/
theorem mmax_le_of_defect {c α : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα1 : α ≤ 1)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K], DefectBound K c α) : MmaxDefect c α := by
  intro r hr
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hB : (0 : ℝ) ≤ 2 * r - c * (r : ℝ) ^ α := by
    have := Real.rpow_le_self_of_one_le hr0 hα1
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ r by linarith) α
    nlinarith
  have hle : Mmax r ≤ ⌊2 * (r : ℝ) - c * (r : ℝ) ^ α⌋₊ := by
    refine csSup_le' fun s hs => ?_
    obtain ⟨K, _, _, m, n, _, _, L, hcrk, rfl⟩ := hs
    have := h K m n L (by omega)
    rw [hcrk] at this
    exact Nat.le_floor this
  calc (Mmax r : ℝ) ≤ ⌊2 * (r : ℝ) - c * (r : ℝ) ^ α⌋₊ := by exact_mod_cast hle
    _ ≤ 2 * r - c * (r : ℝ) ^ α := Nat.floor_le hB

/-- **`δ_M(r) ≥ c r^α`** for `r ≥ 2`, from `M(t) ≤ 2t − c t^α` (`t ≥ 1`). -/
theorem deltaM_ge_of_mmax {c α : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hM : MmaxDefect c α) {r : ℕ} (hr : 2 ≤ r) : c * (r : ℝ) ^ α ≤ (deltaM r : ℝ) := by
  classical
  set B : ℝ := 2 * r - c * (r : ℝ) ^ α with hBdef
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hB0 : 0 ≤ B := by
    have := Real.rpow_le_self_of_one_le hr0 hα1
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ r by linarith) α
    rw [hBdef]; nlinarith
  have hB2 : B ≤ 2 * r := by
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ r by linarith) α
    rw [hBdef]; nlinarith
  have hMg : ∀ t : ℕ, (Mmax t : ℝ) ≤ 2 * t - gF c α t := by
    intro t
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp [Mmax_zero, gF, Real.zero_rpow hα0.ne']
    · exact hM t h
  have hterm : ∀ xy ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun xy => xy.1 + xy.2 ≤ r),
      min r (Mmax xy.1) + min r (Mmax xy.2) ≤ ⌊B⌋₊ := by
    rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter] at hxy
    dsimp only
    refine Nat.le_floor ?_
    have h1 : ((min r (Mmax x) + min r (Mmax y) : ℕ) : ℝ) ≤ (Mmax x : ℝ) + Mmax y := by
      push_cast
      have := min_le_right r (Mmax x); have := min_le_right r (Mmax y)
      exact_mod_cast Nat.add_le_add (min_le_right r (Mmax x)) (min_le_right r (Mmax y))
    have h2 : ((x : ℝ) + y) ^ α ≤ (x : ℝ) ^ α + (y : ℝ) ^ α :=
      Real.rpow_add_le_add_rpow (Nat.cast_nonneg x) (Nat.cast_nonneg y) hα0.le hα1
    have h2c := mul_le_mul_of_nonneg_left h2 hc0
    have h3 := F_mono hα0 hα1 hc0 hc1 (show x + y ≤ r from hxy.2)
    unfold gF at h3
    have hx := hMg x; have hy := hMg y
    unfold gF at hx hy
    push_cast at h3
    rw [hBdef]
    linarith
  have hsup := Finset.sup_le hterm
  have hfl : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le hB0
  have hfl2 : ⌊B⌋₊ ≤ 2 * r := by
    have : (⌊B⌋₊ : ℝ) ≤ 2 * r := hfl.trans hB2
    exact_mod_cast this
  unfold deltaM
  set S : ℕ := ((Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun xy => xy.1 + xy.2 ≤ r)).sup
      (fun xy => min r (Mmax xy.1) + min r (Mmax xy.2)) with hS
  have hS' : (S : ℝ) ≤ ⌊B⌋₊ := by exact_mod_cast hsup
  rw [Nat.cast_sub (le_trans hsup hfl2)]
  push_cast
  linarith

/-- **Theorem 1.1(1) and the first claim of (3)** for Paper III's `M(r)`, with no named hypothesis. -/
theorem mmaxPolyDefect : MmaxPolyDefect := by
  intro α hα0 hα
  have hα1 : α < 1 := hα.trans alphaStar_lt_one
  obtain ⟨c, hc0, hc1, hc⟩ := polyDefect_aux hα0 hα
  have hM : MmaxDefect c α := mmax_le_of_defect hc0.le hc1 hα1.le (fun K _ _ => hc K)
  exact ⟨c, hc0, hM, fun r hr => deltaM_ge_of_mmax hc0.le hc1 hα0 hα1.le hM hr⟩

/-- **Theorem 1.1(3), "in particular"**: `δ_M(r) ≥ (3/4) r^{1/4}`, given `M(5) ≤ 7` and `M(8) ≤ 13` over every
algebraically closed field `K : Type`. -/
theorem deltaQuarter (h5 : ∀ (K : Type) [Field K] [IsAlgClosed K], Base5 K)
    (h8 : ∀ (K : Type) [Field K] [IsAlgClosed K], Base8 K) : DeltaQuarter := by
  intro r hr
  exact deltaM_ge_of_mmax (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (mmax_le_of_defect (by norm_num) (by norm_num) (by norm_num)
      (fun K _ _ => quarterBound (h5 K) (h8 K))) hr

/-- **Theorem 1.1(2)** for Paper III's `M(r)`: `M(r) ≤ 2r − (3/4) r^{1/4}` (`r ≥ 1`), given `M(5) ≤ 7` and
`M(8) ≤ 13` over every algebraically closed field `K : Type`. -/
theorem mmaxQuarter (h5 : ∀ (K : Type) [Field K] [IsAlgClosed K], Base5 K)
    (h8 : ∀ (K : Type) [Field K] [IsAlgClosed K], Base8 K) : MmaxDefect (3 / 4) (1 / 4) :=
  mmax_le_of_defect (by norm_num) (by norm_num) (by norm_num) (fun K _ _ => quarterBound (h5 K) (h8 K))

/-- **Theorem 1.1(2)**, premise-free exponent: `M(r) ≤ 2r − (4/5) r^{1/5}` for `r ≥ 1`. -/
theorem mmaxFifth : MmaxDefect (4 / 5) (1 / 5) :=
  mmax_le_of_defect (by norm_num) (by norm_num) (by norm_num) (fun K _ _ => fifthBound)

end PaperVII
