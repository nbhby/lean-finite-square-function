/- Copyright 2026 Bo Zhou. Licensed under Apache-2.0. -/
module
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace SquareFunction.Path
def C (u:ℝ):ℝ:=2^u*(u+1)
theorem increment (u:ℝ) (hu:1<u) (x y:ℝ) (hx:0≤x) (hy:0≤y):
  (x+y)^u≤x^u+C u*(x^(u-1)*y+y^u) := by
  have hu0:0≤u:=by linarith
  have hc:0≤C u:=by unfold C;positivity
  by_cases hxy:x≤y
  · have h: (x+y)^u≤(2*y)^u := Real.rpow_le_rpow (by positivity) (by linarith) hu0
    rw [Real.mul_rpow (by norm_num) hy] at h
    refine h.trans ?_
    have h' : (2:ℝ)^u*y^u≤C u*y^u := by
      unfold C
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hy _)
      exact le_mul_of_one_le_right (Real.rpow_nonneg (by norm_num) _) (by linarith)
    have hh:0≤x^u+C u*(x^(u-1)*y):=by positivity
    calc
      _≤C u*y^u:=h'
      _≤_:=by rw [mul_add];linarith
  · have hx':0<x:=hy.trans_lt (lt_of_not_ge hxy)
    let z := x+y
    have hz:0<z:=by unfold z;linarith
    have hs : -1≤ -(y/z) := by
      have hh : y/z≤1 := (div_le_iff₀ hz).mpr (by unfold z;linarith)
      linarith
    have hb:=one_add_mul_self_le_rpow_one_add hs hu.le
    have hm:=mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hz.le u)
    have hR : z^u*(1+ -(y/z))^u=x^u := by
      rw [←Real.mul_rpow hz.le (by linarith)]
      congr 1
      unfold z
      field_simp
      ring
    rw [hR] at hm
    have hL:z^u*(1+u*(-(y/z)))=z^u-u*y*z^(u-1) := by
      rw [Real.rpow_sub_one hz.ne']
      ring
    rw [hL] at hm
    have ht:z^(u-1)≤(2*x)^(u-1):=Real.rpow_le_rpow hz.le (by unfold z;linarith) (by linarith)
    rw [Real.mul_rpow (by norm_num) hx] at ht
    have htwo:(2:ℝ)^(u-1)≤2^u:=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hC:u*2^(u-1)≤C u:=by
      unfold C
      have hh:=mul_le_mul_of_nonneg_left htwo hu0
      nlinarith [Real.rpow_nonneg (by norm_num:0≤(2:ℝ)) u]
    have h0 : u*y*z^(u-1)≤C u*(x^(u-1)*y) := by
      calc
        _≤(u*y)*(2^(u-1)*x^(u-1)):=mul_le_mul_of_nonneg_left ht (by positivity)
        _=(u*2^(u-1))*(x^(u-1)*y):=by ring
        _≤_:=mul_le_mul_of_nonneg_right hC (by positivity)
    change z^u≤_
    have hh:0≤C u*y^u:=by positivity
    rw [mul_add]
    linarith
def Q (D:ℕ→ℝ) (n:ℕ):ℝ:=∑j∈Finset.range n,D j^2
theorem Q_nonneg (D:ℕ→ℝ) (n:ℕ):0≤Q D n:=Finset.sum_nonneg fun _ _=>sq_nonneg _
theorem Q_succ (D:ℕ→ℝ) (n:ℕ):Q D (n+1)=Q D n+D n^2:=Finset.sum_range_succ _ _
theorem Q_mono (D:ℕ→ℝ):Monotone (Q D) := by
  intro n m h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) (fun j _ _=>sq_nonneg _)
theorem square_path (u:ℝ) (hu:1<u) (D:ℕ→ℝ) (n:ℕ):
  (Q D n)^u≤C u*(∑j∈Finset.range n,((D j)^2*(Q D j)^(u-1)+(D j^2)^u)) := by
  have hC:0≤C u:=by unfold C;positivity
  induction n with
  | zero => simp [Q,Real.zero_rpow (by linarith: u≠0)]
  | succ n ih =>
    rw [Q_succ,Finset.sum_range_succ]
    have h:=increment u hu (Q D n) (D n^2) (Q_nonneg _ _) (sq_nonneg _)
    rw [mul_add]
    nlinarith only [h,ih,show C u*((Q D n)^(u-1)*D n^2+(D n^2)^u)=C u*(D n^2*(Q D n)^(u-1)+(D n^2)^u) by ring]
theorem predictable_summation (u:ℝ) (hu:1<u) (D M:ℕ→ℝ) (n:ℕ):
    (∑j∈Finset.range n,(M (j+1)^2-M j^2)*(Q D j)^(u-1))≤M n^2*(Q D n)^(u-1) := by
  induction n with
  | zero => simp [Q,Real.zero_rpow (by linarith :u-1≠0)]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : (Q D n)^(u-1)≤(Q D (n+1))^(u-1):=
      Real.rpow_le_rpow (Q_nonneg _ _) (Q_mono D (by omega)) (by linarith)
    calc
      _≤M n^2*(Q D n)^(u-1)+(M (n+1)^2-M n^2)*(Q D n)^(u-1) := add_le_add ih le_rfl
      _=M (n+1)^2*(Q D n)^(u-1):=by ring
      _≤_:=mul_le_mul_of_nonneg_left h (sq_nonneg _)
theorem high_moment_path (u:ℝ) (hu:1<u) (D M:ℕ→ℝ) (n:ℕ) (R:ℝ) (_hR:0≤R)
  (hD:∀j<n,D j=M (j+1)-M j) (hM:∀j≤n,|M j|≤R):
  (∑j∈Finset.range n,(D j^2)^u)≤(2*R)^(2*u-2)*Q D n := by
  unfold Q
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hj':j<n:=Finset.mem_range.mp hj
  have h : |D j|≤2*R := by
    rw [hD j hj']
    exact (abs_sub _ _).trans (by linarith [hM j hj'.le,hM (j+1) (by omega)])
  have hn:0≤|D j|:=abs_nonneg _
  have he:(D j^2)^u=|D j|^(2*u) := by rw [←sq_abs,←Real.rpow_natCast,←Real.rpow_mul hn];norm_num
  rw [he,show 2*u=(2*u-2)+2 by ring,Real.rpow_add_of_nonneg hn (show 0≤2*u-2 by linarith) (show 0≤(2:ℝ) by norm_num),Real.rpow_two,sq_abs]
  rw [show 2*u-2+2-2=2*u-2 by ring]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn h (show 0≤2*u-2 by linarith)) (sq_nonneg _)
end SquareFunction.Path
