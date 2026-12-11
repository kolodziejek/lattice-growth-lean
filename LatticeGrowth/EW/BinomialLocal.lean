module

public import LatticeGrowth.EW.StirlingError
public import LatticeGrowth.EW.LocalLimitTransfer
public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Local binomial mass at the central index

The logarithm of the central mass splits into three factorial remainders,
a square-root correction and two relative-entropy terms. At distance at most
one from the binomial mean, all these errors are of order `1/n`.
-/

public section

open Real ProbabilityTheory Filter

namespace LatticeGrowth

private noncomputable def factorialError (n : ℕ) :=
  log (n.factorial : ℝ) - ((n : ℝ) * log n - n + log n / 2 + log (2 * π) / 2)

private theorem entropy_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : |x-y| ≤ 1) (hcomp : y ≤ 2*x) :
    0 ≤ x * log (x/y) - (x-y) ∧ x * log (x/y) - (x-y) ≤ 1/y ∧ |log (x/y)| ≤ 2/y := by
  have hlo := one_sub_inv_le_log_of_pos (div_pos hx hy)
  have hhi := log_le_sub_one_of_pos (div_pos hx hy)
  rw [inv_div] at hlo
  have lo : x - y ≤ x * log (x/y) := by
    calc x - y = x * (1 - y/x) := by field
         _ ≤ _ := mul_le_mul_of_nonneg_left hlo hx.le
  have hi : x * log (x/y) - (x-y) ≤ (x-y)^2 / y := by
    calc _ ≤ x * (x/y - 1) - (x-y) := by gcongr
         _ = _ := by field
  have h' := abs_le.mp hxy
  have sq : (x-y)^2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-(x-y)) (by linarith : 0 ≤ 1+(x-y))]
  refine ⟨by linarith, hi.trans (div_le_div_of_nonneg_right sq hy.le), abs_le.mpr ⟨?_, ?_⟩⟩
  · apply le_trans _ hlo
    apply (le_sub_iff_add_le).mpr
    field_simp
    nlinarith [mul_nonneg hy.le (by linarith : 0 ≤ 1+(x-y))]
  · apply hhi.trans
    field_simp
    linarith

private theorem log_normalized_mass (p : unitInterval) {k j : ℕ} (hk : 0 < k) (hj : 0 < j)
    (hp : 0 < (p : ℝ)) (hq : 0 < 1-(p:ℝ)) :
    let n := k+j
    let x := (k:ℝ)
    let y := (j:ℝ)
    let a := (n:ℝ)*(p:ℝ)
    let b := (n:ℝ)*(1-(p:ℝ))
    log (sqrt (2*π*((n:ℝ)+1)*(p:ℝ)*(1-(p:ℝ))) * (binomial n p).real {k}) =
      factorialError n - factorialError k - factorialError j +
      (log (((n:ℝ)+1)/n) - log (x/a) - log (y/b))/2 -
      (x*log (x/a) - (x-a)) - (y*log (y/b) - (y-b)) := by
  dsimp only
  rw [binomial_real_singleton, Nat.add_sub_cancel_left, Nat.cast_add_choose]
  simp only [factorialError, Nat.cast_add]
  simp (disch := positivity) only [log_mul, log_sqrt, log_div, Real.log_pow]
  ring

private theorem log_bound_near_mean (p : unitInterval) {k j : ℕ} (hk : 0 < k) (hj : 0 < j)
    (hp : 0 < (p : ℝ)) (hq : 0 < 1-(p:ℝ))
    (hdev : |(k:ℝ)-(k+j:ℕ)*(p:ℝ)| ≤ 1)
    (hcompK : (k+j:ℕ)*(p:ℝ) ≤ 2*k)
    (hcompJ : (k+j:ℕ)*(1-(p:ℝ)) ≤ 2*j) :
    |log (sqrt (2*π*((k+j:ℕ)+1 : ℝ)*(p:ℝ)*(1-(p:ℝ))) * (binomial (k+j) p).real {k})| ≤
      (4 + 4/(p:ℝ) + 4/(1-(p:ℝ))) / (k+j:ℕ) := by
  let N : ℝ := (k+j:ℕ)
  let a := N*(p:ℝ)
  let b := N*(1-(p:ℝ))
  have hN : 0 < N := by dsimp [N]; positivity
  have ha : 0 < a := mul_pos hN hp
  have hb : 0 < b := mul_pos hN hq
  have hsplit : (j:ℝ)-b = -((k:ℝ)-a) := by simp [a,b,N]; ring
  have ek := entropy_bounds (x := (k:ℝ)) (by positivity) ha hdev hcompK
  have ej := entropy_bounds (x := (j:ℝ)) (by positivity) hb
    (by simpa only [hsplit, abs_neg] using hdev) hcompJ
  have ekLog := abs_le.mp ek.2.2
  have ejLog := abs_le.mp ej.2.2
  have en := log_factorial_stirling_bounds (n := k+j) (by omega)
  have ex := log_factorial_stirling_bounds hk
  have ey := log_factorial_stirling_bounds hj
  change 0 ≤ factorialError (k+j) ∧ factorialError (k+j) ≤ 1/(12*N) at en
  change 0 ≤ factorialError k ∧ factorialError k ≤ 1/(12*k) at ex
  change 0 ≤ factorialError j ∧ factorialError j ≤ 1/(12*j) at ey
  have ex' : (1:ℝ)/(12*k) ≤ 2/a := by
    apply (div_le_div_iff₀ (by positivity) ha).mpr
    change a ≤ 2*k at hcompK
    linarith
  have ey' : (1:ℝ)/(12*j) ≤ 2/b := by
    apply (div_le_div_iff₀ (by positivity) hb).mpr
    change b ≤ 2*j at hcompJ
    linarith
  have hn' : 1/(12*N) ≤ 1/N := by gcongr; linarith
  have hl : 0 ≤ log ((N+1)/N) := log_nonneg (by apply (le_div_iff₀ hN).mpr; linarith)
  have hu : log ((N+1)/N) ≤ 1/N := by
    have := log_le_sub_one_of_pos (show 0 < (N+1)/N by positivity)
    have h : (N+1)/N - 1 = 1/N := by field
    rwa [h] at this
  have heq : (4 + 4/(p:ℝ) + 4/(1-(p:ℝ))) / N = 4/N + 4/a + 4/b := by
    dsimp [a,b]
    field
  rw [log_normalized_mass p hk hj hp hq]
  change |factorialError (k+j) - factorialError k - factorialError j +
    (log ((N+1)/N) - log ((k:ℝ)/a) - log ((j:ℝ)/b))/2 -
    ((k:ℝ)*log ((k:ℝ)/a)-((k:ℝ)-a)) - ((j:ℝ)*log ((j:ℝ)/b)-((j:ℝ)-b))| ≤ _
  rw [heq, abs_le]
  have h0 := one_div_pos.mpr hN
  have h1 := one_div_pos.mpr ha
  have h2 := one_div_pos.mpr hb
  simp only [div_eq_mul_inv] at en ex ey ex' ey' hn' hl hu ekLog ejLog ek ej h0 h1 h2 ⊢
  constructor <;> linarith only [en.1,en.2,ex.1,ex.2,ey.1,ey.2,ex',ey',hn',hl,hu,
    ekLog.1,ekLog.2,ejLog.1,ejLog.2,ek.1,ek.2.1,ej.1,ej.2.1,h0,h1,h2]

/-- The binomial mass in De Moivre's identity for `eq:gLp` has relative error of
order `1/L`, with a constant depending only on the interior success parameter. -/
theorem binomial_mass_at_mean (p : unitInterval) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      |sqrt (2*π*(L:ℝ)*(p:ℝ)*(1-(p:ℝ))) * (binomial (L-1) p).real {⌊(L:ℝ)*(p:ℝ)⌋₊} - 1|
        ≤ C/(L:ℝ) := by
  let A := 4 + 4/(p:ℝ) + 4/(1-(p:ℝ))
  have hq : 0 < 1-(p:ℝ) := sub_pos.mpr hp'
  have hA : 0 < A := by dsimp [A]; positivity
  apply abs_sub_one_le_div_of_log_bound _ (show 0 < 2*A by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2/(p:ℝ)) (2/(1-(p:ℝ))))
  filter_upwards [eventually_ge_atTop (N+2)] with L hL
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
  simp only [Nat.succ_sub_one, Nat.cast_succ]
  let k := ⌊((n:ℝ)+1)*(p:ℝ)⌋₊
  let j := n-k
  have hn : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have ha := (div_lt_iff₀ hp).mp ((le_max_left _ _).trans_lt (hN.trans_le hn))
  have hb := (div_lt_iff₀ hq).mp ((le_max_right _ _).trans_lt (hN.trans_le hn))
  have hf : (k:ℝ) ≤ ((n:ℝ)+1)*(p:ℝ) := Nat.floor_le (by positivity)
  have hf' : ((n:ℝ)+1)*(p:ℝ) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hkn : k ≤ n := by
    have h : (k:ℝ) < (n:ℝ)+1 := hf.trans_lt (by nlinarith [mul_pos (show 0 < (n:ℝ)+1 by positivity) hq])
    apply Nat.le_of_lt_succ
    exact_mod_cast (show (k:ℝ) < (n+1:ℕ) by simpa using h)
  have hjn : k+j = n := by dsimp [j]; omega
  have hjr : (k:ℝ)+(j:ℝ) = n := by exact_mod_cast hjn
  have hdev : |(k:ℝ)-(n:ℝ)*(p:ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hk : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by linarith)
  have hj : 0 < j := by exact_mod_cast (show 0 < (j:ℝ) by linarith)
  have hcompK : (n:ℝ)*(p:ℝ) ≤ 2*k := by linarith
  have hcompJ : (n:ℝ)*(1-(p:ℝ)) ≤ 2*j := by linarith
  have hl := log_bound_near_mean p hk hj hp hq (by simpa only [hjn] using hdev)
    (by simpa only [hjn] using hcompK) (by simpa only [hjn] using hcompJ)
  rw [hjn] at hl
  constructor
  · rw [binomial_real_singleton]
    have hchoose : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    positivity
  · apply hl.trans
    exact (div_le_div_iff₀ hn0 (by positivity)).mpr (by nlinarith [mul_nonneg hA.le (by linarith : 0 ≤ (n:ℝ)-1)])

end LatticeGrowth
