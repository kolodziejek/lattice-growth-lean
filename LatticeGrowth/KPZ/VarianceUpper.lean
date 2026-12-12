module

public import LatticeGrowth.EW.Variance
public import LatticeGrowth.KPZ.VarianceMaster
public import LatticeGrowth.Path.ExitMean
public import LatticeGrowth.Stationary.MeanExit
public import LatticeGrowth.Stationary.TiltedVarianceExit
public import LatticeGrowth.Stationary.TiltedVarianceLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exit-point means and stationary variance upper bounds under approximate polymer convexity

This module sums the localized master exit-point tail estimate `prop:variance-master` at scale
`ε = η N^{-1/3}` to prove Corollary `cor:variance-exits` (`eq:variance-exit-mean-X`,
`eq:variance-exit-mean-Y`, `eq:variance-upper`) with a single uniform constant `C > 0` across
endpoints `max(m, n) ≤ C₀ N` (including off-characteristic endpoints and both axes) and opposite
tilts `|s| ≤ a`. Specializing to `s = 0` and discharging the choice of `a > 0` from
`0 ∈ int(𝒟(μ) ∩ 𝒟(ν))` yields the upper bound of Theorem `thm:variance` (`eq:variance-matching`)
on the zero-tilt characteristic window (`def:window`, `eq:window`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace LatticeGrowth

/-- Completing the square in `log N` gives the uniform bound
`sup_{N ≥ 1} N^3 exp(-c (log N)^2) ≤ exp(9 / (4c))` (`cor:variance-exits`). -/
theorem pow_three_mul_exp_neg_sq_log_le {c N : ℝ} (hc : 0 < c) (hN : 1 ≤ N) :
    N ^ 3 * Real.exp (-c * (Real.log N) ^ 2) ≤ Real.exp (9 / (4 * c)) := by
  have hNpos : 0 < N := by linarith
  let L : ℝ := Real.log N
  have hN_eq : N = Real.exp L := (Real.exp_log hNpos).symm
  have hN3 : N ^ 3 = Real.exp (3 * L) := by
    rw [hN_eq]
    calc
      (Real.exp L) ^ 3 = Real.exp L * (Real.exp L * Real.exp L) := by ring
      _ = Real.exp (3 * L) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  rw [hN3, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ c * (L - 3 / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have hid : 3 * L + -c * L ^ 2 = 9 / (4 * c) - c * (L - 3 / (2 * c)) ^ 2 := by
    field_simp [hc.ne']
    ring
  linarith

/-- Finite geometric sum bound `∑_{j < L} exp(-x j) ≤ 1 / x + 1` for every `x > 0` and `L : ℕ`,
using `1 + x ≤ exp x` (`cor:variance-exits`). -/
theorem geom_sum_exp_neg_le {x : ℝ} (hx : 0 < x) (L : ℕ) :
    (∑ j ∈ Finset.range L, Real.exp (-x * (j : ℝ))) ≤ 1 / x + 1 := by
  let q : ℝ := Real.exp (-x)
  have hterm (j : ℕ) : Real.exp (-x * (j : ℝ)) = q ^ j := by
    dsimp [q]
    rw [show -x * (j : ℝ) = (j : ℝ) * (-x) by ring, Real.exp_nat_mul]
  simp_rw [hterm]
  have htelesc : ∀ k : ℕ, (1 - q) * ∑ j ∈ Finset.range k, q ^ j = 1 - q ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hq_nonneg : 0 ≤ q := (Real.exp_pos _).le
  have h1x_pos : 0 < 1 + x := by linarith
  have hq_le : q ≤ 1 / (1 + x) := by
    rw [le_div_iff₀ h1x_pos]
    calc
      q * (1 + x) ≤ q * Real.exp x :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp x]) hq_nonneg
      _ = 1 := by
        dsimp [q]
        rw [← Real.exp_add]
        simp
  have h1_sub_q : x / (1 + x) ≤ 1 - q := by
    have : 1 - 1 / (1 + x) = x / (1 + x) := by
      field_simp [h1x_pos.ne']
      ring
    linarith
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range L, q ^ j :=
    Finset.sum_nonneg fun j _ => pow_nonneg hq_nonneg j
  have hprod_le : (x / (1 + x)) * ∑ j ∈ Finset.range L, q ^ j ≤ 1 := by
    calc
      (x / (1 + x)) * ∑ j ∈ Finset.range L, q ^ j
        ≤ (1 - q) * ∑ j ∈ Finset.range L, q ^ j :=
          mul_le_mul_of_nonneg_right h1_sub_q hsum_nonneg
      _ = 1 - q ^ L := htelesc L
      _ ≤ 1 := by linarith [pow_nonneg hq_nonneg L]
  have hquot_pos : 0 < x / (1 + x) := div_pos hx h1x_pos
  have hdiv : ∑ j ∈ Finset.range L, q ^ j ≤ 1 / (x / (1 + x)) := by
    rw [le_div_iff₀' hquot_pos]
    exact hprod_le
  have hsimp : 1 / (x / (1 + x)) = 1 / x + 1 := by
    field_simp [hx.ne', h1x_pos.ne']
  rwa [hsimp] at hdiv

/-- Scalar summation of the localized master tail bound over `0 ≤ h < m` at scale
`ε = min(ε₀, 1) N^{-1/3}` (`cor:variance-exits`). -/
theorem scalar_exit_tail_sum_bound
    {ε₀ c₁ C₁ C₀ vmin : ℝ}
    (hε₀ : 0 < ε₀) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hC₀ : 0 < C₀) (hvmin : 0 < vmin) :
    let η := min ε₀ 1
    let α := (1 / 2) * vmin * η ^ 2
    let B₀ := Real.exp (C₁ * η ^ 3)
    let CX := 1 + B₀ * (1 / α + 1) + C₀ * C₁ * Real.exp (81 / (4 * c₁))
    0 < CX ∧
    ∀ {N vx ds : ℝ} {m : ℕ} {p : ℕ → ℝ},
      1 ≤ N →
      (m : ℝ) ≤ C₀ * N →
      vmin ≤ vx →
      (∀ h < m, p h ≤ 1) →
      (∀ h < m,
        let ε := η / N ^ (1 / 3 : ℝ)
        p h ≤ Real.exp (-(1 / 2) * vx * ((h : ℝ) - ds) * ε ^ 2 + C₁ * N * ε ^ 3) +
          C₁ * N ^ 2 * Real.exp (-c₁ * (Real.log (2 / ε)) ^ 2)) →
      ∑ h ∈ Finset.range m, p h ≤ max ds 0 + CX * N ^ (2 / 3 : ℝ) := by
  intro η α B₀ CX
  have hη_pos : 0 < η := lt_min hε₀ zero_lt_one
  have hη_le1 : η ≤ 1 := min_le_right _ _
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hB₀_pos : 0 < B₀ := Real.exp_pos _
  have hCX_pos : 0 < CX := by
    dsimp [CX]
    have : 0 < 1 / α + 1 := by positivity
    positivity
  refine ⟨hCX_pos, ?_⟩
  intro N vx ds m p hN hmN hvx hp1 hpmaster
  have hN_pos : 0 < N := by linarith
  have hN13_ge1 : 1 ≤ N ^ (1 / 3 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have hN13_pos : 0 < N ^ (1 / 3 : ℝ) := by linarith
  have hN23_ge1 : 1 ≤ N ^ (2 / 3 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have hN23_pos : 0 < N ^ (2 / 3 : ℝ) := by linarith
  have hN13_sq : (N ^ (1 / 3 : ℝ)) ^ 2 = N ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast (N ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hN13_cu : (N ^ (1 / 3 : ℝ)) ^ 3 = N := by
    rw [← Real.rpow_natCast (N ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hN_pos.le]
    norm_num
  let ε : ℝ := η / N ^ (1 / 3 : ℝ)
  have hε_pos : 0 < ε := div_pos hη_pos hN13_pos
  have hNε3 : C₁ * N * ε ^ 3 = C₁ * η ^ 3 := by
    dsimp [ε]
    rw [div_pow, hN13_cu]
    field_simp [hN_pos.ne']
  have hε2 : ε ^ 2 = η ^ 2 / N ^ (2 / 3 : ℝ) := by
    dsimp [ε]
    rw [div_pow, hN13_sq]
  -- Bad-event per-step bound: `C₁ * N^2 * exp(-c₁ (log(2/ε))^2) ≤ C₁ * N^2 * exp(-(c₁/9)(log N)^2)`.
  have hlog_ge : (1 / 3 : ℝ) * Real.log N ≤ Real.log (2 / ε) := by
    have h2ε : N ^ (1 / 3 : ℝ) ≤ 2 / ε := by
      dsimp [ε]
      rw [div_div_eq_mul_div]
      have h2η : 1 ≤ 2 / η := (one_le_div hη_pos).mpr (by linarith)
      calc
        N ^ (1 / 3 : ℝ) = 1 * N ^ (1 / 3 : ℝ) := (one_mul _).symm
        _ ≤ (2 / η) * N ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right h2η hN13_pos.le
        _ = 2 * N ^ (1 / 3 : ℝ) / η := by ring
    have hlog_rpow : Real.log (N ^ (1 / 3 : ℝ)) = (1 / 3 : ℝ) * Real.log N :=
      Real.log_rpow hN_pos (1 / 3 : ℝ)
    rw [← hlog_rpow]
    exact Real.log_le_log hN13_pos h2ε
  have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg hN
  have hlog_sq : (1 / 9 : ℝ) * (Real.log N) ^ 2 ≤ (Real.log (2 / ε)) ^ 2 := by
    have hnn : 0 ≤ (1 / 3 : ℝ) * Real.log N := by positivity
    nlinarith
  let badTerm : ℝ := C₁ * N ^ 2 * Real.exp (-c₁ * (Real.log (2 / ε)) ^ 2)
  have hbad_nonneg : 0 ≤ badTerm := by dsimp [badTerm]; positivity
  -- Split the sum at `k₀ = ⌈max ds 0⌉₊`.
  let dpos : ℝ := max ds 0
  have hdpos_nn : 0 ≤ dpos := le_max_right ds 0
  let k₀ : ℕ := ⌈dpos⌉₊
  have hk₀_ge_dpos : dpos ≤ (k₀ : ℝ) := Nat.le_ceil dpos
  have hk₀_ge_ds : ds ≤ (k₀ : ℝ) := (le_max_left ds 0).trans hk₀_ge_dpos
  have hk₀_lt : (k₀ : ℝ) ≤ dpos + 1 := (Nat.ceil_lt_add_one hdpos_nn).le
  -- Bound each summand by `(if h < k₀ then 1 else B₀ * exp(-(α / N^{2/3}) * (h - k₀))) + badTerm`.
  let x : ℝ := α / N ^ (2 / 3 : ℝ)
  have hx_pos : 0 < x := div_pos hα_pos hN23_pos
  let mainBound : ℕ → ℝ := fun h =>
    if h < k₀ then 1 else B₀ * Real.exp (-x * ((h - k₀ : ℕ) : ℝ)) + badTerm
  have hpt_le : ∀ h ∈ Finset.range m, p h ≤ mainBound h := by
    intro h hh
    have hhm : h < m := Finset.mem_range.mp hh
    dsimp only [mainBound]
    split_ifs with hlt
    · exact hp1 h hhm
    · have hk₀_le_h : k₀ ≤ h := Nat.le_of_not_lt hlt
      have hds_le_h : ds ≤ (h : ℝ) := hk₀_ge_ds.trans (Nat.cast_le.mpr hk₀_le_h)
      have hdiff_ge : ((h - k₀ : ℕ) : ℝ) ≤ (h : ℝ) - ds := by
        rw [Nat.cast_sub hk₀_le_h]
        linarith
      have hquad :
          -(1 / 2) * vx * ((h : ℝ) - ds) * ε ^ 2 ≤ -x * ((h - k₀ : ℕ) : ℝ) := by
        rw [hε2]
        have h1 : vmin * η ^ 2 * ((h - k₀ : ℕ) : ℝ) ≤ vx * η ^ 2 * ((h : ℝ) - ds) := by
          have hnn1 : 0 ≤ ((h - k₀ : ℕ) : ℝ) := Nat.cast_nonneg _
          have hnn2 : 0 ≤ η ^ 2 := sq_nonneg η
          calc
            vmin * η ^ 2 * ((h - k₀ : ℕ) : ℝ)
              ≤ vmin * η ^ 2 * ((h : ℝ) - ds) :=
                mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
            _ ≤ vx * η ^ 2 * ((h : ℝ) - ds) := by
                have hhd : 0 ≤ (h : ℝ) - ds := by linarith
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvx hnn2) hhd
        dsimp only [x, α]
        have hdiv_le :
            ((1 / 2) * vmin * η ^ 2 * ((h - k₀ : ℕ) : ℝ)) / N ^ (2 / 3 : ℝ) ≤
              ((1 / 2) * vx * η ^ 2 * ((h : ℝ) - ds)) / N ^ (2 / 3 : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hN23_pos.le
        have hlhs :
            -(1 / 2) * vx * ((h : ℝ) - ds) * (η ^ 2 / N ^ (2 / 3 : ℝ)) =
              -(((1 / 2) * vx * η ^ 2 * ((h : ℝ) - ds)) / N ^ (2 / 3 : ℝ)) := by
          ring
        have hrhs :
            -((1 / 2) * vmin * η ^ 2 / N ^ (2 / 3 : ℝ)) * ((h - k₀ : ℕ) : ℝ) =
              -(((1 / 2) * vmin * η ^ 2 * ((h - k₀ : ℕ) : ℝ)) / N ^ (2 / 3 : ℝ)) := by
          ring
        rw [hlhs, hrhs]
        linarith
      have hexp_main :
          Real.exp (-(1 / 2) * vx * ((h : ℝ) - ds) * ε ^ 2 + C₁ * N * ε ^ 3) ≤
            B₀ * Real.exp (-x * ((h - k₀ : ℕ) : ℝ)) := by
        rw [hNε3, add_comm, Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) hB₀_pos.le
      exact (hpmaster h hhm).trans (add_le_add hexp_main le_rfl)
  have hsum_le1 : ∑ h ∈ Finset.range m, p h ≤ ∑ h ∈ Finset.range m, mainBound h :=
    Finset.sum_le_sum hpt_le
  -- Bound `∑_{h < m} mainBound h` by splitting at `min m k₀`.
  have hmain_split :
      ∑ h ∈ Finset.range m, mainBound h ≤
        (k₀ : ℝ) + B₀ * (1 / x + 1) + (m : ℝ) * badTerm := by
    by_cases hmk : m ≤ k₀
    · have hall_lt : ∀ h ∈ Finset.range m, mainBound h = 1 := by
        intro h hh
        have : h < k₀ := (Finset.mem_range.mp hh).trans_le hmk
        simp [mainBound, this]
      rw [Finset.sum_congr rfl hall_lt]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hmk_r : (m : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr hmk
      have hgeom_nn : 0 ≤ B₀ * (1 / x + 1) := by positivity
      have hm_bad_nn : 0 ≤ (m : ℝ) * badTerm := mul_nonneg (Nat.cast_nonneg m) hbad_nonneg
      linarith
    · have hmk' : k₀ < m := Nat.lt_of_not_le hmk
      let L : ℕ := m - k₀
      have hm_eq : k₀ + L = m := Nat.add_sub_of_le hmk'.le
      have hsplit_sum :
          ∑ h ∈ Finset.range m, mainBound h =
            (∑ h ∈ Finset.range k₀, mainBound h) +
              ∑ j ∈ Finset.range L, mainBound (k₀ + j) := by
        rw [← hm_eq, Finset.sum_range_add]
      rw [hsplit_sum]
      have hhead : ∑ h ∈ Finset.range k₀, mainBound h = (k₀ : ℝ) := by
        have hlt : ∀ h ∈ Finset.range k₀, mainBound h = 1 := by
          intro h hh
          simp [mainBound, Finset.mem_range.mp hh]
        rw [Finset.sum_congr rfl hlt]
        simp
      have htail :
          ∑ j ∈ Finset.range L, mainBound (k₀ + j) =
            B₀ * (∑ j ∈ Finset.range L, Real.exp (-x * (j : ℝ))) + (L : ℝ) * badTerm := by
        have hge : ∀ j ∈ Finset.range L,
            mainBound (k₀ + j) = B₀ * Real.exp (-x * (j : ℝ)) + badTerm := by
          intro j _
          have hnot : ¬ (k₀ + j < k₀) := by omega
          have hsub : k₀ + j - k₀ = j := Nat.add_sub_cancel_left k₀ j
          simp [mainBound, hnot, hsub]
        rw [Finset.sum_congr rfl hge, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
      rw [hhead, htail]
      have hgeom := geom_sum_exp_neg_le hx_pos L
      have hL_le_m : (L : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m k₀)
      have h1 : B₀ * (∑ j ∈ Finset.range L, Real.exp (-x * (j : ℝ))) ≤ B₀ * (1 / x + 1) :=
        mul_le_mul_of_nonneg_left hgeom hB₀_pos.le
      have h2 : (L : ℝ) * badTerm ≤ (m : ℝ) * badTerm :=
        mul_le_mul_of_nonneg_right hL_le_m hbad_nonneg
      linarith
  -- Bound each of the three pieces in terms of `N^{2/3}`.
  have hpiece1 : (k₀ : ℝ) ≤ dpos + 1 * N ^ (2 / 3 : ℝ) := by linarith
  have hpiece2 : B₀ * (1 / x + 1) ≤ B₀ * (1 / α + 1) * N ^ (2 / 3 : ℝ) := by
    have hx_inv : 1 / x = N ^ (2 / 3 : ℝ) / α := by
      dsimp [x]
      field_simp [hα_pos.ne', hN23_pos.ne']
    rw [hx_inv]
    have hlin : N ^ (2 / 3 : ℝ) / α + 1 ≤ (1 / α + 1) * N ^ (2 / 3 : ℝ) := by
      have : N ^ (2 / 3 : ℝ) / α = (1 / α) * N ^ (2 / 3 : ℝ) := by ring
      linarith
    calc
      B₀ * (N ^ (2 / 3 : ℝ) / α + 1) ≤ B₀ * ((1 / α + 1) * N ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlin hB₀_pos.le
      _ = B₀ * (1 / α + 1) * N ^ (2 / 3 : ℝ) := by ring
  have hpiece3 :
      (m : ℝ) * badTerm ≤ C₀ * C₁ * Real.exp (81 / (4 * c₁)) * N ^ (2 / 3 : ℝ) := by
    have hexp_bad :
        Real.exp (-c₁ * (Real.log (2 / ε)) ^ 2) ≤
          Real.exp (-(c₁ / 9) * (Real.log N) ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hc9 : 0 < c₁ / 9 := by positivity
    have hsq_comp := pow_three_mul_exp_neg_sq_log_le hc9 hN
    have h81 : 9 / (4 * (c₁ / 9)) = 81 / (4 * c₁) := by
      field_simp [hc₁.ne']
      ring
    rw [h81] at hsq_comp
    calc
      (m : ℝ) * badTerm
        ≤ (C₀ * N) * badTerm := mul_le_mul_of_nonneg_right hmN hbad_nonneg
      _ = C₀ * C₁ * (N ^ 3 * Real.exp (-c₁ * (Real.log (2 / ε)) ^ 2)) := by
          dsimp [badTerm]
          ring
      _ ≤ C₀ * C₁ * (N ^ 3 * Real.exp (-(c₁ / 9) * (Real.log N) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_bad (by positivity)) (by positivity)
      _ ≤ C₀ * C₁ * Real.exp (81 / (4 * c₁)) :=
          mul_le_mul_of_nonneg_left hsq_comp (by positivity)
      _ = C₀ * C₁ * Real.exp (81 / (4 * c₁)) * 1 := (mul_one _).symm
      _ ≤ C₀ * C₁ * Real.exp (81 / (4 * c₁)) * N ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hN23_ge1 (by positivity)
  have htotal :
      (k₀ : ℝ) + B₀ * (1 / x + 1) + (m : ℝ) * badTerm ≤ dpos + CX * N ^ (2 / 3 : ℝ) := by
    dsimp [CX]
    linarith
  exact hsum_le1.trans (hmain_split.trans htotal)

/-- The exponential-moment condition `0 ∈ int(𝒟(μ) ∩ 𝒟(ν))` of Theorem `thm:variance`
(`eq:0_in_interior`) yields a positive parameter `a > 0` with `[-4a, 4a]` inside the admissible
opposite-tilt domain `𝒥` (`eq:J_def`). -/
theorem exists_Icc_subset_stationaryTiltDomain {μ ν : Measure ℝ}
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν)) :
    ∃ a > 0, Icc (-4 * a) (4 * a) ⊆ stationaryTiltDomain μ ν := by
  rw [interior_inter] at hdom
  have h0 : (0 : ℝ) ∈ stationaryTiltDomain μ ν := by
    rw [stationaryTiltDomain, interior_inter]
    refine ⟨hdom.1, ?_⟩
    have hneg0 : -(0 : ℝ) ∈ interior (integrableExpSet id ν) := by simpa using hdom.2
    exact interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage continuous_neg) hneg0
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  refine ⟨δ / 5, by positivity, ?_⟩
  intro t ht
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Uniform positive lower and finite upper bounds on `K_η''(t)` across any nonempty compact
interval `[u, v] ⊆ int(𝒟(η))` for a nondegenerate probability law `η` (`thm:variance`,
`cor:variance-exits`). -/
theorem exists_uniform_cgf_curvature_Icc {η : Measure ℝ} [IsProbabilityMeasure η]
    (hnη : ∀ x : ℝ, η ≠ Measure.dirac x)
    {u v : ℝ} (huv : u ≤ v)
    (hdom : Icc u v ⊆ interior (integrableExpSet id η)) :
    ∃ vmin vmax : ℝ, 0 < vmin ∧ vmin ≤ vmax ∧
      ∀ t ∈ Icc u v,
        vmin ≤ iteratedDeriv 2 (cgf id η) t ∧ iteratedDeriv 2 (cgf id η) t ≤ vmax := by
  have hne : (Icc u v).Nonempty := nonempty_Icc.mpr huv
  have hcont : ContinuousOn (iteratedDeriv 2 (cgf id η)) (Icc u v) := fun t ht =>
    (analyticOnNhd_iteratedDeriv_cgf id η 2 t (hdom ht)).continuousAt.continuousWithinAt
  obtain ⟨t₁, ht₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨t₂, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hpos : 0 < iteratedDeriv 2 (cgf id η) t₁ :=
    iteratedDeriv_two_cgf_pos_of_nonDirac hnη (hdom ht₁)
  have hle : iteratedDeriv 2 (cgf id η) t₁ ≤ iteratedDeriv 2 (cgf id η) t₂ :=
    (isMinOn_iff.mp hmin u ⟨le_rfl, huv⟩).trans (isMaxOn_iff.mp hmax u ⟨le_rfl, huv⟩)
  exact ⟨_, _, hpos, hle, fun t ht =>
    ⟨isMinOn_iff.mp hmin t ht, isMaxOn_iff.mp hmax t ht⟩⟩

/-- Uniform positive lower and finite upper bounds on both tilted cumulant curvatures
`K_μ''(s)` and `K_ν''(-s)` across `|s| ≤ a` for nondegenerate laws (`thm:variance`,
`cor:variance-exits`). -/
theorem exists_uniform_cgf_curvatures {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    {a : ℝ} (ha : 0 < a)
    (hJ : Icc (-4 * a) (4 * a) ⊆ stationaryTiltDomain μ ν) :
    ∃ vmin vmax : ℝ, 0 < vmin ∧ vmin ≤ vmax ∧
      ∀ {s : ℝ}, |s| ≤ a →
        (vmin ≤ iteratedDeriv 2 (cgf id μ) s ∧ iteratedDeriv 2 (cgf id μ) s ≤ vmax) ∧
        (vmin ≤ iteratedDeriv 2 (cgf id ν) (-s) ∧ iteratedDeriv 2 (cgf id ν) (-s) ≤ vmax) := by
  obtain ⟨hμI, hνI⟩ :=
    Icc_subset_interior_integrableExpSet_of_stationaryTiltDomain (by ring) hJ
  have hsub : Icc (-a) a ⊆ Icc (-4 * a) (4 * a) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨vmin₁, vmax₁, hpos₁, hle₁, hbd₁⟩ :=
    exists_uniform_cgf_curvature_Icc hnμ (by linarith : -a ≤ a) (hsub.trans hμI)
  obtain ⟨vmin₂, vmax₂, hpos₂, _, hbd₂⟩ :=
    exists_uniform_cgf_curvature_Icc hnν (by linarith : -a ≤ a) (hsub.trans hνI)
  refine ⟨min vmin₁ vmin₂, max vmax₁ vmax₂, lt_min hpos₁ hpos₂,
    ((min_le_left _ _).trans hle₁).trans (le_max_left _ _), ?_⟩
  intro s hs
  have hsK : s ∈ Icc (-a) a := abs_le.mp hs
  have hnsK : -s ∈ Icc (-a) a := ⟨by linarith [hsK.2], by linarith [hsK.1]⟩
  exact ⟨⟨(min_le_left _ _).trans (hbd₁ s hsK).1, (hbd₁ s hsK).2.trans (le_max_left _ _)⟩,
    ⟨(min_le_right _ _).trans (hbd₂ (-s) hnsK).1, (hbd₂ (-s) hnsK).2.trans (le_max_right _ _)⟩⟩

/-- At zero tilt, `iteratedDeriv 2 (cgf id η) 0` equals the variance `Var[id; η]`
(`eq:Delta_s`, `thm:variance`). -/
theorem iteratedDeriv_two_cgf_zero {η : Measure ℝ} [IsProbabilityMeasure η]
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id η)) :
    iteratedDeriv 2 (cgf id η) 0 = Var[id; η] := by
  rw [← variance_tilted_mul h0]
  simp

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ConditionalUpdate μ ν}

/-- Exact polymer convexity with parameter `γ` persists at every admissible opposite tilt
(`cor:opposite-tilts`, `PC`). -/
theorem PolymerConvexWith.oppositeTilt {γ : ℝ} (hPC : D.PolymerConvexWith γ) (s : ℝ)
    (hμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hν : Integrable (fun y => Real.exp (-s * y)) ν) :
    (D.oppositeTilt s hμ hν).PolymerConvexWith γ := by
  have hsuppμ : (μ.tilted (fun x => s * x)).support = μ.support :=
    Subset.antisymm (tilted_absolutelyContinuous _ _).support_mono
      (absolutelyContinuous_tilted hμ).support_mono
  have hsuppν : (ν.tilted (fun y => -s * y)).support = ν.support :=
    Subset.antisymm (tilted_absolutelyContinuous _ _).support_mono
      (absolutelyContinuous_tilted hν).support_mono
  have hdom : polymerDomain (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)) γ =
      polymerDomain μ ν γ := by
    simp only [polymerDomain, hsuppμ, hsuppν]
  have hphi (u : ℝ) : (D.oppositeTilt s hμ hν).polymerPhi γ u = D.polymerPhi γ u := by
    funext r
    simp only [polymerPhi, theta_oppositeTilt]
  refine ⟨hPC.pos, hPC.monotoneOnGaps.oppositeTilt s hμ hν, fun u hu => ?_⟩
  rw [hdom, hphi u]
  exact hPC.2.2 u hu

/-- Assumption `PC` persists at every admissible opposite tilt (`cor:opposite-tilts`, `PC`). -/
theorem PolymerConvexOnGaps.oppositeTilt (hPC : D.PolymerConvexOnGaps) (s : ℝ)
    (hμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hν : Integrable (fun y => Real.exp (-s * y)) ν) :
    (D.oppositeTilt s hμ hν).PolymerConvexOnGaps := by
  rcases hPC with ⟨γ, hγ⟩
  exact ⟨γ, hγ.oppositeTilt s hμ hν⟩

/-- Approximate polymer convexity with parameters `(r₀, C_APC)` persists at every admissible
opposite tilt (`cor:opposite-tilts`, `APC`). -/
theorem ApproxPolymerConvexWith.oppositeTilt {r₀ C_APC : ℝ}
    (hAPC : D.ApproxPolymerConvexWith r₀ C_APC) (s : ℝ)
    (hμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hν : Integrable (fun y => Real.exp (-s * y)) ν) :
    let := isProbabilityMeasure_tilted hμ
    let := isProbabilityMeasure_tilted hν
    (D.oppositeTilt s hμ hν).ApproxPolymerConvexWith r₀ C_APC := by
  let := isProbabilityMeasure_tilted hμ
  let := isProbabilityMeasure_tilted hν
  have hsuppμ : (μ.tilted (fun x => s * x)).support = μ.support :=
    Subset.antisymm (tilted_absolutelyContinuous _ _).support_mono
      (absolutelyContinuous_tilted hμ).support_mono
  have hsuppν : (ν.tilted (fun y => -s * y)).support = ν.support :=
    Subset.antisymm (tilted_absolutelyContinuous _ _).support_mono
      (absolutelyContinuous_tilted hν).support_mono
  refine ⟨hAPC.monotoneOnGaps.oppositeTilt s hμ hν, ?_, hAPC.r0_mem, hAPC.nonneg, ?_⟩
  · simpa only [hsuppμ, hsuppν] using hAPC.convex_gapSet
  · intro u hu r hr v hv w hw hcut hvw
    rw [hsuppμ, hsuppν] at hv hw
    have hfac :
        (D.oppositeTilt s hμ hν).polymerFactor
          (hAPC.monotoneOnGaps.oppositeTilt s hμ hν) r u v w =
          D.polymerFactor hAPC.monotoneOnGaps r u v w := by
      simp only [polymerFactor, diniRoute_oppositeTilt s hAPC.monotoneOnGaps hμ hν,
        theta_oppositeTilt]
    rw [hfac]
    exact hAPC.polymerFactor_le hu hr hv hw hcut hvw

/-- Assumption `APC` persists at every admissible opposite tilt (`cor:opposite-tilts`, `APC`). -/
theorem ApproxPolymerConvexOnGaps.oppositeTilt (hAPC : D.ApproxPolymerConvexOnGaps) (s : ℝ)
    (hμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hν : Integrable (fun y => Real.exp (-s * y)) ν) :
    let := isProbabilityMeasure_tilted hμ
    let := isProbabilityMeasure_tilted hν
    (D.oppositeTilt s hμ hν).ApproxPolymerConvexOnGaps := by
  let := isProbabilityMeasure_tilted hμ
  let := isProbabilityMeasure_tilted hν
  rcases hAPC with ⟨r₀, C_APC, h⟩
  exact ⟨r₀, C_APC, h.oppositeTilt s hμ hν⟩

/-- Finite tail-sum decomposition of the coupled annealed horizontal exit mean (`cor:variance-exits`,
`eq:variance-exit-mean-X`). -/
theorem coupledAnnealedExit_fst_eq_sum (hD : D.MonotoneOnGaps) (a b : ℝ) (m n : ℕ) :
    D.coupledAnnealedExit hD a b (fun π : UpRightPath m n => π.exit.1) =
      ∑ h ∈ Finset.range m,
        ∫ ω, (D.diniPathMeasure hD a b ω m n).real {π | h + 1 ≤ π.exit.1}
          ∂uniformInputMeasure := by
  unfold coupledAnnealedExit
  have hquenched (ω : InputSite → ℝ) :
      (∫ π : UpRightPath m n, (π.exit.1 : ℝ) ∂D.diniPathMeasure hD a b ω m n) =
        ∑ h ∈ Finset.range m,
          (D.diniPathMeasure hD a b ω m n).real {π | h + 1 ≤ π.exit.1} := by
    rw [integral_exit_eq_sum (D.diniTransitionField hD a b ω)
      (fun π : UpRightPath m n => π.exit.1) (fun π => π.exit_le.1)]
    rfl
  simp_rw [hquenched]
  exact integral_finsetSum (Finset.range m) fun h _ =>
    D.integrable_diniPathMeasure_real hD a b m n {π | h + 1 ≤ π.exit.1}

/-- Uniform horizontal exit-mean upper bound `eq:variance-exit-mean-X` in `cor:variance-exits`,
covering both axes and all endpoints with `max(m, n) ≤ C₀ N`. -/
theorem coupledAnnealedExit_fst_le
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    {a C₀ : ℝ} (ha : 0 < a) (hC₀ : 0 < C₀)
    (hJ : Icc (-4 * a) (4 * a) ⊆ stationaryTiltDomain μ ν) :
    ∃ CX > 0, ∀ {N : ℝ}, 1 ≤ N → ∀ {s : ℝ}, |s| ≤ a →
      ∀ {m n : ℕ}, max (m : ℝ) (n : ℝ) ≤ C₀ * N →
        let vx := iteratedDeriv 2 (cgf id μ) s
        let vy := iteratedDeriv 2 (cgf id ν) (-s)
        let Δ := (m : ℝ) * vx - (n : ℝ) * vy
        D.coupledAnnealedExit hAPC.monotoneOnGaps s (-s)
          (fun π : UpRightPath m n => π.exit.1) ≤
          max Δ 0 / vx + CX * N ^ (2 / 3 : ℝ) := by
  obtain ⟨hμI, _⟩ :=
    Icc_subset_interior_integrableExpSet_of_stationaryTiltDomain (by ring) hJ
  have hsub : Icc (-a) a ⊆ Icc (-4 * a) (4 * a) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨ε₀, hε₀, c₁, hc₁, C₁, hC₁, hmaster⟩ := D.variance_master hnμ hAPC ha hC₀ hJ
  obtain ⟨vmin, _, hvmin_pos, _, hcurv⟩ :=
    exists_uniform_cgf_curvature_Icc hnμ (by linarith : -a ≤ a) (hsub.trans hμI)
  obtain ⟨hCX_pos, hscalar⟩ := scalar_exit_tail_sum_bound hε₀ hc₁ hC₁ hC₀ hvmin_pos
  refine ⟨_, hCX_pos, ?_⟩
  intro N hN s hs m n hmax
  dsimp only
  let vx := iteratedDeriv 2 (cgf id μ) s
  let vy := iteratedDeriv 2 (cgf id ν) (-s)
  let Δ := (m : ℝ) * vx - (n : ℝ) * vy
  have hvx_min : vmin ≤ vx := (hcurv s (abs_le.mp hs)).1
  have hvx_pos : 0 < vx := hvmin_pos.trans_le hvx_min
  have hmax_div : max (Δ / vx) 0 = max Δ 0 / vx := by
    rcases le_total 0 Δ with hΔ | hΔ
    · rw [max_eq_left (div_nonneg hΔ hvx_pos.le), max_eq_left hΔ]
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hΔ hvx_pos.le), max_eq_right hΔ, zero_div]
  rw [D.coupledAnnealedExit_fst_eq_sum hAPC.monotoneOnGaps s (-s) m n, ← hmax_div]
  have hmN : (m : ℝ) ≤ C₀ * N := (le_max_left (m : ℝ) (n : ℝ)).trans hmax
  refine hscalar hN hmN hvx_min (fun h _ => ?_) (fun h hhm => ?_)
  · have hpt : ∀ ω, (D.diniPathMeasure hAPC.monotoneOnGaps s (-s) ω m n).real
        {π | h + 1 ≤ π.exit.1} ≤ 1 := fun _ =>
      (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    exact (integral_mono
      (D.integrable_diniPathMeasure_real hAPC.monotoneOnGaps s (-s) m n _)
      (integrable_const 1) hpt).trans_eq (by simp)
  · intro ε
    have hN13_ge1 : 1 ≤ N ^ (1 / 3 : ℝ) := Real.one_le_rpow hN (by norm_num)
    have hη_pos : 0 < min ε₀ 1 := lt_min hε₀ zero_lt_one
    have hε_pos : 0 < ε := div_pos hη_pos (by linarith)
    have hε_le : ε ≤ ε₀ :=
      (div_le_self hη_pos.le hN13_ge1).trans (min_le_left _ _)
    exact hmaster hN hhm hmax hε_pos hε_le hs

/-- Exit-point means and opposite-tilt variance sandwich (`cor:variance-exits`,
`eq:variance-exit-mean-X`, `eq:variance-exit-mean-Y`, `eq:variance-upper`).
One constant `C > 0` works simultaneously for every `N ≥ 1`, every `|s| ≤ a`, and every
`m, n : ℕ` (including off-characteristic endpoints and both axes) with `max(m, n) ≤ C₀ N`. -/
theorem variance_exits
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    {a C₀ : ℝ} (ha : 0 < a) (hC₀ : 0 < C₀)
    (hJ : Icc (-4 * a) (4 * a) ⊆ stationaryTiltDomain μ ν) :
    ∃ C > 0, ∀ {N : ℝ}, 1 ≤ N → ∀ {s : ℝ}, |s| ≤ a →
      ∀ {m n : ℕ}, max (m : ℝ) (n : ℝ) ≤ C₀ * N →
        let vx := iteratedDeriv 2 (cgf id μ) s
        let vy := iteratedDeriv 2 (cgf id ν) (-s)
        let Δ := (m : ℝ) * vx - (n : ℝ) * vy
        let eX := D.coupledAnnealedExit hAPC.monotoneOnGaps s (-s)
          (fun π : UpRightPath m n => π.exit.1)
        let eY := D.coupledAnnealedExit hAPC.monotoneOnGaps s (-s)
          (fun π : UpRightPath m n => π.exit.2)
        let V := D.coupledHeightVariance s (-s) m n
        eX ≤ max Δ 0 / vx + C * N ^ (2 / 3 : ℝ) ∧
          eY ≤ max (-Δ) 0 / vy + C * N ^ (2 / 3 : ℝ) ∧
          |Δ| ≤ V ∧
          V ≤ |Δ| + C * N ^ (2 / 3 : ℝ) := by
  have hC : D.ConvexOnGaps := hAPC.convexOnGaps
  have hK_sub : Icc (-a) a ⊆ stationaryTiltDomain μ ν := fun s hs =>
    hJ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨CX, hCX_pos, hEX⟩ := D.coupledAnnealedExit_fst_le hnμ hAPC ha hC₀ hJ
  obtain ⟨vmin, vmax, hvmin_pos, hvmin_le_vmax, hcurv⟩ :=
    exists_uniform_cgf_curvatures hnμ hnν ha hJ
  obtain ⟨Crem, hCrem_nn, hrem⟩ :=
    exists_uniform_tilted_variance_exit_lengths hC isCompact_Icc hK_sub
  let CV : ℝ := 2 * vmax * CX + Crem * Real.sqrt C₀
  let CY : ℝ := (CV + Crem * Real.sqrt C₀) / (2 * vmin)
  let C : ℝ := max CX (max CV CY)
  have hC_pos : 0 < C := hCX_pos.trans_le (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro N hN s hs m n hmax
  dsimp only
  let vx := iteratedDeriv 2 (cgf id μ) s
  let vy := iteratedDeriv 2 (cgf id ν) (-s)
  let Δ := (m : ℝ) * vx - (n : ℝ) * vy
  let eX := D.coupledAnnealedExit hAPC.monotoneOnGaps s (-s)
    (fun π : UpRightPath m n => π.exit.1)
  let eY := D.coupledAnnealedExit hAPC.monotoneOnGaps s (-s)
    (fun π : UpRightPath m n => π.exit.2)
  let V := D.coupledHeightVariance s (-s) m n
  have hsK : s ∈ Icc (-a) a := abs_le.mp hs
  have hvx_bd := (hcurv hs).1
  have hvy_bd := (hcurv hs).2
  have hvx_pos : 0 < vx := hvmin_pos.trans_le hvx_bd.1
  have hvy_pos : 0 < vy := hvmin_pos.trans_le hvy_bd.1
  have hN23_pos : 0 < N ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  -- Bound `sqrt m` and `sqrt n` by `sqrt C₀ * N^{2/3}`.
  have hsqrtN_le : Real.sqrt N ≤ N ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hsqrt_m : Real.sqrt (m : ℝ) ≤ Real.sqrt C₀ * N ^ (2 / 3 : ℝ) := by
    have hmN : (m : ℝ) ≤ C₀ * N := (le_max_left (m : ℝ) (n : ℝ)).trans hmax
    calc
      Real.sqrt (m : ℝ) ≤ Real.sqrt (C₀ * N) := Real.sqrt_le_sqrt hmN
      _ = Real.sqrt C₀ * Real.sqrt N := Real.sqrt_mul hC₀.le N
      _ ≤ Real.sqrt C₀ * N ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrtN_le (Real.sqrt_nonneg C₀)
  have hsqrt_n : Real.sqrt (n : ℝ) ≤ Real.sqrt C₀ * N ^ (2 / 3 : ℝ) := by
    have hnN : (n : ℝ) ≤ C₀ * N := (le_max_right (m : ℝ) (n : ℝ)).trans hmax
    calc
      Real.sqrt (n : ℝ) ≤ Real.sqrt (C₀ * N) := Real.sqrt_le_sqrt hnN
      _ = Real.sqrt C₀ * Real.sqrt N := Real.sqrt_mul hC₀.le N
      _ ≤ Real.sqrt C₀ * N ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrtN_le (Real.sqrt_nonneg C₀)
  -- Unpack both tilted variance–exit remainder bounds with proof-irrelevant `MonotoneOnGaps`.
  obtain ⟨hremY, hremX⟩ := hrem s hsK m n
  have hM_eq : hC.monotoneOnGaps = hAPC.monotoneOnGaps := Subsingleton.elim _ _
  have heX_eq :
      D.coupledAnnealedExit hC.monotoneOnGaps s (-s) (fun π : UpRightPath m n => π.exit.1) = eX :=
    congrArg (fun hD => D.coupledAnnealedExit hD s (-s) (fun π : UpRightPath m n => π.exit.1))
      hM_eq
  have heY_eq :
      D.coupledAnnealedExit hC.monotoneOnGaps s (-s) (fun π : UpRightPath m n => π.exit.2) = eY :=
    congrArg (fun hD => D.coupledAnnealedExit hD s (-s) (fun π : UpRightPath m n => π.exit.2))
      hM_eq
  rw [heY_eq] at hremY
  rw [heX_eq] at hremX
  -- 1. Horizontal exit mean bound.
  have heX_bd_CX : eX ≤ max Δ 0 / vx + CX * N ^ (2 / 3 : ℝ) := hEX hN hs hmax
  have heX_bd : eX ≤ max Δ 0 / vx + C * N ^ (2 / 3 : ℝ) := by
    have : CX * N ^ (2 / 3 : ℝ) ≤ C * N ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hN23_pos.le
    linarith
  -- 2. Exact lower bound `|Δ| ≤ V`.
  have hV_low : |Δ| ≤ V :=
    tilted_variance_ge_abs_cgf_imbalance s hAPC.monotoneOnGaps (hK_sub hsK) m n
  -- 3. Variance upper bound from the horizontal variance–exit identity.
  have habs_id₁ : -Δ + 2 * max Δ 0 = |Δ| := by
    rcases le_total 0 Δ with hΔ | hΔ
    · rw [max_eq_left hΔ, abs_of_nonneg hΔ]; ring
    · rw [max_eq_right hΔ, abs_of_nonpos hΔ]; ring
  have hV_sub : V - (-Δ + 2 * vx * eX) ≤ Crem * Real.sqrt (m : ℝ) :=
    (le_abs_self _).trans hremX
  have h2vx_eX :
      2 * vx * eX ≤ 2 * max Δ 0 + 2 * vmax * CX * N ^ (2 / 3 : ℝ) := by
    have hmul : 2 * vx * eX ≤ 2 * vx * (max Δ 0 / vx + CX * N ^ (2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left heX_bd_CX (by positivity)
    have hcancel : 2 * vx * (max Δ 0 / vx + CX * N ^ (2 / 3 : ℝ)) =
        2 * max Δ 0 + 2 * vx * CX * N ^ (2 / 3 : ℝ) := by
      field_simp [hvx_pos.ne']
    rw [hcancel] at hmul
    have hvx_le : 2 * vx * CX * N ^ (2 / 3 : ℝ) ≤ 2 * vmax * CX * N ^ (2 / 3 : ℝ) := by
      have : 0 ≤ CX * N ^ (2 / 3 : ℝ) := by positivity
      nlinarith [hvx_bd.2]
    linarith
  have hrem_m_le : Crem * Real.sqrt (m : ℝ) ≤ Crem * Real.sqrt C₀ * N ^ (2 / 3 : ℝ) := by
    calc
      Crem * Real.sqrt (m : ℝ) ≤ Crem * (Real.sqrt C₀ * N ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_m hCrem_nn
      _ = Crem * Real.sqrt C₀ * N ^ (2 / 3 : ℝ) := by ring
  have hV_bd_CV : V ≤ |Δ| + CV * N ^ (2 / 3 : ℝ) := by
    dsimp [CV]
    linarith
  have hV_bd : V ≤ |Δ| + C * N ^ (2 / 3 : ℝ) := by
    have hCV_le : CV ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have : CV * N ^ (2 / 3 : ℝ) ≤ C * N ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hCV_le hN23_pos.le
    linarith
  -- 4. Vertical exit-mean bound from the vertical variance–exit identity.
  have habs_id₂ : |Δ| - Δ = 2 * max (-Δ) 0 := by
    rcases le_total 0 Δ with hΔ | hΔ
    · rw [abs_of_nonneg hΔ, max_eq_right (by linarith : -Δ ≤ 0)]; ring
    · rw [abs_of_nonpos hΔ, max_eq_left (by linarith : 0 ≤ -Δ)]; ring
  have hY_sub : (Δ + 2 * vy * eY) - V ≤ Crem * Real.sqrt (n : ℝ) :=
    (neg_le_abs _).trans hremY |> fun h => by linarith
  have hrem_n_le : Crem * Real.sqrt (n : ℝ) ≤ Crem * Real.sqrt C₀ * N ^ (2 / 3 : ℝ) := by
    calc
      Crem * Real.sqrt (n : ℝ) ≤ Crem * (Real.sqrt C₀ * N ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_n hCrem_nn
      _ = Crem * Real.sqrt C₀ * N ^ (2 / 3 : ℝ) := by ring
  have h2vy_eY :
      2 * vy * eY ≤ 2 * max (-Δ) 0 + (CV + Crem * Real.sqrt C₀) * N ^ (2 / 3 : ℝ) := by
    linarith
  have heY_bd_CY : eY ≤ max (-Δ) 0 / vy + CY * N ^ (2 / 3 : ℝ) := by
    have hdiv : eY ≤ (2 * max (-Δ) 0 + (CV + Crem * Real.sqrt C₀) * N ^ (2 / 3 : ℝ)) / (2 * vy) :=
      (le_div_iff₀' (by positivity : 0 < 2 * vy)).mpr h2vy_eY
    have hsplit :
        (2 * max (-Δ) 0 + (CV + Crem * Real.sqrt C₀) * N ^ (2 / 3 : ℝ)) / (2 * vy) =
          max (-Δ) 0 / vy + ((CV + Crem * Real.sqrt C₀) / (2 * vy)) * N ^ (2 / 3 : ℝ) := by
      field_simp [hvy_pos.ne']
    rw [hsplit] at hdiv
    have hCV_nn : 0 ≤ CV + Crem * Real.sqrt C₀ := by
      dsimp [CV]
      have : 0 ≤ vmax := hvmin_pos.le.trans hvmin_le_vmax
      positivity
    have hvy_min :
        (CV + Crem * Real.sqrt C₀) / (2 * vy) ≤ CY := by
      dsimp [CY]
      exact div_le_div_of_nonneg_left hCV_nn (by positivity) (by linarith [hvy_bd.1])
    have : ((CV + Crem * Real.sqrt C₀) / (2 * vy)) * N ^ (2 / 3 : ℝ) ≤ CY * N ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hvy_min hN23_pos.le
    linarith
  have heY_bd : eY ≤ max (-Δ) 0 / vy + C * N ^ (2 / 3 : ℝ) := by
    have hCY_le : CY ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have : CY * N ^ (2 / 3 : ℝ) ≤ C * N ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hCY_le hN23_pos.le
    linarith
  exact ⟨heX_bd, heY_bd, hV_low, hV_bd⟩

/-- At zero tilt, the common-uniform height variance coincides with the stationary product-space
endpoint variance `D.heightVariance m n = Var(H_{m,n})` (`thm:variance`). -/
theorem coupledHeightVariance_zero (m n : ℕ) :
    D.coupledHeightVariance 0 0 m n = D.heightVariance m n := by
  have law := (measurePreserving_boundaryQuantileEnvironment μ ν).hasLaw.identDistrib
    (MeasurePreserving.id (inputMeasure μ ν)).hasLaw
  have hV := (law.comp (D.measurable_inputHeight m n)).variance_eq
  have hz : (fun x : ℝ => (0 : ℝ) * x) = 0 := by funext x; simp
  simpa only [coupledHeightVariance, heightVariance, hz, tilted_zero, Function.comp_def,
    id_eq] using hV

/-- Zero-tilt specialization of `cor:variance-exits` (`eq:variance-exit-mean-X`,
`eq:variance-exit-mean-Y`, `eq:variance-upper`), discharging the small tilt interval from the
exponential-moment hypothesis `0 ∈ int(𝒟(μ) ∩ 𝒟(ν))` (`eq:0_in_interior`). -/
theorem variance_exits_zero
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C > 0, ∀ {N : ℝ}, 1 ≤ N →
      ∀ {m n : ℕ}, max (m : ℝ) (n : ℝ) ≤ C₀ * N →
        let vx := Var[id; μ]
        let vy := Var[id; ν]
        let Δ₀ := (m : ℝ) * vx - (n : ℝ) * vy
        D.meanExitX hAPC.monotoneOnGaps m n ≤ max Δ₀ 0 / vx + C * N ^ (2 / 3 : ℝ) ∧
          D.meanExitY hAPC.monotoneOnGaps m n ≤ max (-Δ₀) 0 / vy + C * N ^ (2 / 3 : ℝ) ∧
          |Δ₀| ≤ D.heightVariance m n ∧
          D.heightVariance m n ≤ |Δ₀| + C * N ^ (2 / 3 : ℝ) := by
  obtain ⟨a, ha, hJ⟩ := exists_Icc_subset_stationaryTiltDomain hdom
  obtain ⟨C, hC_pos, hexits⟩ := D.variance_exits hnμ hnν hAPC ha hC₀ hJ
  have hdom' := hdom
  rw [interior_inter] at hdom'
  have hvx0 : iteratedDeriv 2 (cgf id μ) 0 = Var[id; μ] := iteratedDeriv_two_cgf_zero hdom'.1
  have hvy0 : iteratedDeriv 2 (cgf id ν) (-0) = Var[id; ν] := by
    simpa only [neg_zero] using iteratedDeriv_two_cgf_zero hdom'.2
  refine ⟨C, hC_pos, ?_⟩
  intro N hN m n hmax
  have h0_le : |(0 : ℝ)| ≤ a := by simpa using ha.le
  obtain ⟨h1, h2, h3, h4⟩ := hexits hN h0_le hmax
  dsimp only at h1 h2 h3 h4 ⊢
  rw [hvx0, hvy0] at h1 h2 h3 h4
  have heX0 :
      D.coupledAnnealedExit hAPC.monotoneOnGaps 0 (-0) (fun π : UpRightPath m n => π.exit.1) =
        D.meanExitX hAPC.monotoneOnGaps m n := by
    rw [neg_zero]
    exact (D.annealedExit_eq_uniform hAPC.monotoneOnGaps (fun π : UpRightPath m n => π.exit.1)).symm
  have heY0 :
      D.coupledAnnealedExit hAPC.monotoneOnGaps 0 (-0) (fun π : UpRightPath m n => π.exit.2) =
        D.meanExitY hAPC.monotoneOnGaps m n := by
    rw [neg_zero]
    exact (D.annealedExit_eq_uniform hAPC.monotoneOnGaps (fun π : UpRightPath m n => π.exit.2)).symm
  have hV0 : D.coupledHeightVariance 0 (-0) m n = D.heightVariance m n := by
    rw [neg_zero]
    exact D.coupledHeightVariance_zero m n
  rw [heX0] at h1
  rw [heY0] at h2
  rw [hV0] at h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Upper half of Theorem `thm:variance` (`eq:variance-matching`) on the zero-tilt characteristic
window (`def:window`, `eq:window`): under nondegeneracy, `APC`, and
`0 ∈ int(𝒟(μ) ∩ 𝒟(ν))` (`eq:0_in_interior`), there exists `C > 0` such that
`Var(H_{m,n}) ≤ C N^{2/3}` for all `N ≥ 1` and all `(m, n)` in the zero-tilt characteristic
window. -/
theorem characteristic_variance_upper
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    {c₀ C₀ A : ℝ} (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ {N : ℝ}, 1 ≤ N →
      ∀ {m n : ℕ},
        c₀ * N ≤ max (m : ℝ) (n : ℝ) →
        max (m : ℝ) (n : ℝ) ≤ C₀ * N →
        |(m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]| ≤ A * N ^ (2 / 3 : ℝ) →
        D.heightVariance m n ≤ C * N ^ (2 / 3 : ℝ) := by
  have hC₀ : 0 < C₀ := hc₀.trans_le hcC
  obtain ⟨C₁, hC₁_pos, hzero⟩ := D.variance_exits_zero hnμ hnν hAPC hdom hC₀
  refine ⟨A + C₁, by linarith, ?_⟩
  intro N hN m n _hmin hmax hwin
  have hV := (hzero hN hmax).2.2.2
  calc
    D.heightVariance m n
      ≤ |(m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]| + C₁ * N ^ (2 / 3 : ℝ) := hV
    _ ≤ A * N ^ (2 / 3 : ℝ) + C₁ * N ^ (2 / 3 : ℝ) := add_le_add hwin le_rfl
    _ = (A + C₁) * N ^ (2 / 3 : ℝ) := by ring

end ConditionalUpdate

end LatticeGrowth
