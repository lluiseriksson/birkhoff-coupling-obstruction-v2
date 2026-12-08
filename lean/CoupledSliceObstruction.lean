/-
  CoupledSliceObstruction.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of:
    (1) Exact Z_2 spin-slice transfer kernels (decoupled, source-weighted, symmetrized, open-chain)
    (2) Exact single-step diameter (a/b)^(2L), exponential volume degeneration, and strict non-tightness
    (3) Strong-Coupling Saturation Principle: exact odd Rayleigh lower bound, row-sum upper bound,
        and proof that sup_{w > 0} rho(D_w K_L) = (a^L - b^L)/(a^L + b^L) = kappa(K_L)
    (4) Exact m-step decoupled diameter and algebraic logarithmic blocking wall
    (5) Step-2 coupling awakening identity, exact L=2 separation of ferro vs antiferro couplings,
        and general-L >= 2 open-chain ferromagnetic step-2 worsening by exact 1D transfer recurrence
    (6) Complete 4-eigenvalue L=2 character-basis spectral resolution:
        positivity, strict total ordering 0 < lambda_- < mu_- < mu_+ < lambda_+,
        4D basis completeness, geometric & algebraic simplicity, and sharp subdominant ratio bounds
-/

import BirkhoffCore

namespace BirkhoffObstruction

section SpinSlice

open Classical

variable {F : Type} [OrdField F]

/-- Configuration space Omega_L = {+1, -1}^L represented as Fin L -> Bool. -/
abbrev Cfg (L : Nat) := Fin L → Bool

/-- Spin value s_i(sigma) in {+1, -1}. -/
def spin (b : Bool) : F := if b then 1 else -1

/-- Constant all-plus and all-minus configurations. -/
def cfgPlus (L : Nat) : Cfg L := fun _ => true
def cfgMinus (L : Nat) : Cfg L := fun _ => false

/-- Global Z_2 spin-flip involution. -/
def cfgFlip {L : Nat} (σ : Cfg L) : Cfg L := fun i => !(σ i)

/-- Append a spin at site L (zero-Mathlib replacement for cfgSnoc). -/
def cfgSnoc {L : Nat} (σ : Cfg L) (b : Bool) : Cfg (L + 1) :=
  fun i => if h : i.val < L then σ ⟨i.val, h⟩ else b

theorem cfgSnoc_last {L : Nat} (σ : Cfg L) (b : Bool) :
    cfgSnoc σ b (Fin.last L) = b := by
  unfold cfgSnoc Fin.last; dsimp; simp

theorem cfgSnoc_castSucc {L : Nat} (σ : Cfg L) (b : Bool) (j : Fin L) :
    cfgSnoc σ b j.castSucc = σ j := by
  unfold cfgSnoc Fin.castSucc; dsimp; simp [j.isLt]

theorem cfg_eq_snoc {L : Nat} (σ : Cfg (L + 1)) :
    σ = cfgSnoc (fun j : Fin L => σ j.castSucc) (σ (Fin.last L)) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · rw [cfgSnoc_last]
  · intro j; rw [cfgSnoc_castSucc]

theorem cfgFlip_invol {L : Nat} (σ : Cfg L) : cfgFlip (cfgFlip σ) = σ := by
  funext i; unfold cfgFlip; cases σ i <;> rfl

/-- Symmetric two-level temporal bond kernel k_{a,b}(s, t). -/
def bondKernel (a b : F) (s t : Bool) : F := if s == t then a else b

/-- Decoupled L-site transfer kernel K_L(sigma, tau) = prod_i k_{a,b}(sigma_i, tau_i). -/
def decoupledKernel (a b : F) (L : Nat) (σ τ : Cfg L) : F :=
  tensorKernel (fun (_ : Fin L) => bondKernel a b) σ τ

/-- Source-weighted coupled transfer kernel T_w = D_w K_L. -/
def coupledKernel (a b : F) (L : Nat) (w : Cfg L → F) (σ τ : Cfg L) : F :=
  w σ * decoupledKernel a b L σ τ

/-- Symmetrized reversible coupled kernel S_s = D_s K_L D_s (where s^2 = w). -/
def symCoupledKernel (a b : F) (L : Nat) (s : Cfg L → F) (σ τ : Cfg L) : F :=
  s σ * decoupledKernel a b L σ τ * s τ

theorem bondKernel_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) (s t : Bool) :
    (0 : F) < bondKernel a b s t := by
  unfold bondKernel; cases s <;> cases t <;> simpa

theorem decoupledKernel_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) (L : Nat) (σ τ : Cfg L) :
    (0 : F) < decoupledKernel a b L σ τ :=
  finProd_pos (fun j => bondKernel_pos ha hb (σ j) (τ j))

/-! ## Part 1: Single-Step Exact Diameter, Blindness, and Exponential Volume Degeneration -/

/-- Lemma 11 (Exact 1-Site Cross-Ratio Bound): for a > b > 0, R_{k_{a,b}} ≤ (a/b)^2,
    attained identically at (true, false; true, false). -/
theorem bondKernel_crossRatio_le {a b : F} (hb : (0 : F) < b) (hab : b < a)
    (s s' t t' : Bool) :
    crossRatio (bondKernel a b) s s' t t' ≤ (a / b) ^ 2 := by
  have ha : (0 : F) < a := OrdField.lt_trans hb hab
  have hba : b ≤ a := le_of_lt_f hab
  have h1 : b ^ 2 ≤ a ^ 2 := pow_mono_le_f (le_of_lt_f hb) hba 2
  have hba_pos : (0 : F) < b ^ 2 := pow_pos_f hb 2
  have ha_pos : (0 : F) < a ^ 2 := pow_pos_f ha 2
  have hab_pos : (0 : F) < a * b := OrdField.mul_pos ha hb
  have h1_le : (1 : F) ≤ (a / b) ^ 2 := by
    rw [pow_div_f (ne_of_gt_f hb) 2, le_div_iff_f hba_pos]
    have e : (1 : F) * b ^ 2 = b ^ 2 := by grind
    rw [e]; exact h1
  have hba_le : (b / a) ^ 2 ≤ (a / b) ^ 2 := by
    rw [pow_div_f (ne_of_gt_f ha) 2, pow_div_f (ne_of_gt_f hb) 2, div_le_div_iff_f ha_pos hba_pos]
    exact mul_le_mul_f h1 h1 (le_of_lt_f hba_pos) (le_of_lt_f ha_pos)
  have hne_a : a ≠ 0 := ne_of_gt_f ha
  have hne_b : b ≠ 0 := ne_of_gt_f hb
  unfold crossRatio bondKernel
  cases s <;> cases s' <;> cases t <;> cases t' <;> simp <;>
  first
  | (have e : a * a / (a * a) = 1 := by grind
     rw [e]; exact h1_le)
  | (have e : b * b / (b * b) = 1 := by grind
     rw [e]; exact h1_le)
  | (have e : a * b / (a * b) = 1 := by grind
     rw [e]; exact h1_le)
  | (have e : a * b / (b * a) = 1 := by grind
     rw [e]; exact h1_le)
  | (have e : b * a / (a * b) = 1 := by grind
     rw [e]; exact h1_le)
  | (have e : b * a / (b * a) = 1 := by grind
     rw [e]; exact h1_le)
  | (have e : a * a / (b * b) = (a / b) ^ 2 := by grind
     rw [e]; exact le_refl_f _)
  | (have e : b * b / (a * a) = (b / a) ^ 2 := by grind
     rw [e]; exact hba_le)

theorem bondKernel_crossRatio_antipodal {a b : F} (hb : b ≠ 0) :
    crossRatio (bondKernel a b) true false true false = (a / b) ^ 2 := by
  unfold crossRatio bondKernel
  simp
  grind

/-- Theorem 12 (Exact Single-Step Projective Diameter of Decoupled, Coupled, and Symmetrized Kernels):
    For any L, any a > b > 0, and any strictly positive spatial weight w > 0 (and s > 0),
    K_L, T_w = D_w K_L, and S_s = D_s K_L D_s all have exact cross-ratio diameter ((a/b)^L)^2,
    attained identically at the antipodal quadruple (cfgPlus, cfgMinus; cfgPlus, cfgMinus). -/
theorem coupled_and_sym_blind_exact {a b : F} (hb : (0 : F) < b) (hab : b < a)
    (L : Nat) (w s : Cfg L → F)
    (hw : ∀ σ, (0 : F) < w σ) (hs : ∀ σ, (0 : F) < s σ) :
    (∀ σ σ' τ τ', crossRatio (coupledKernel a b L w) σ σ' τ τ' ≤ ((a / b) ^ L) ^ 2) ∧
    (∀ σ σ' τ τ', crossRatio (symCoupledKernel a b L s) σ σ' τ τ' ≤ ((a / b) ^ L) ^ 2) ∧
    crossRatio (coupledKernel a b L w) (cfgPlus L) (cfgMinus L) (cfgPlus L) (cfgMinus L) = ((a / b) ^ L) ^ 2 ∧
    crossRatio (symCoupledKernel a b L s) (cfgPlus L) (cfgMinus L) (cfgPlus L) (cfgMinus L) = ((a / b) ^ L) ^ 2 := by
  have ha : (0 : F) < a := OrdField.lt_trans hb hab
  have hdec := tensor_diameter_exact (fun (_ : Fin L) => bondKernel a b) (fun _ => (a / b) ^ 2)
    (fun _ => bondKernel_pos ha hb)
    (fun _ => bondKernel_crossRatio_le hb hab)
    (cfgPlus L) (cfgMinus L) (cfgPlus L) (cfgMinus L)
    (fun _ => bondKernel_crossRatio_antipodal (ne_of_gt_f hb))
  have hprod : finProd (fun _ : Fin L => (a / b) ^ 2) = ((a / b) ^ L) ^ 2 := by
    rw [finProd_const]
    have hpow2 : ∀ (x : F) (k : Nat), (x ^ 2) ^ k = (x ^ k) ^ 2 := by
      intro x k; induction k with
      | zero => grind
      | succ p ihp =>
          have e1 : (x ^ 2) ^ (p + 1) = (x ^ 2) ^ p * x ^ 2 := Lean.Grind.Semiring.pow_succ (x ^ 2) p
          have e2 : x ^ (p + 1) = x ^ p * x := Lean.Grind.Semiring.pow_succ x p
          rw [e1, e2, ihp]; grind
    exact hpow2 (a / b) L
  rw [hprod] at hdec
  have hKpos := decoupledKernel_pos ha hb L
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ σ' τ τ'
    have h := crossRatio_sourceWeighted (decoupledKernel a b L) w hKpos (fun x => ne_of_gt_f (hw x)) σ σ' τ τ'
    exact h.symm ▸ hdec.1 σ σ' τ τ'
  · intro σ σ' τ τ'
    have h := crossRatio_symWeighted (decoupledKernel a b L) s hKpos hs σ σ' τ τ'
    exact h.symm ▸ hdec.1 σ σ' τ τ'
  · have h := crossRatio_sourceWeighted (decoupledKernel a b L) w hKpos (fun x => ne_of_gt_f (hw x))
      (cfgPlus L) (cfgMinus L) (cfgPlus L) (cfgMinus L)
    exact h.trans hdec.2
  · have h := crossRatio_symWeighted (decoupledKernel a b L) s hKpos hs
      (cfgPlus L) (cfgMinus L) (cfgPlus L) (cfgMinus L)
    exact h.trans hdec.2

/-- Exact rational form of Birkhoff's single-step contraction factor:
    ((a/b)^L - 1) / ((a/b)^L + 1) = (a^L - b^L) / (a^L + b^L). -/
theorem birkhoff_contraction_factor_eq {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) (L : Nat) :
    ((a / b) ^ L - 1) / ((a / b) ^ L + 1) = (a ^ L - b ^ L) / (a ^ L + b ^ L) := by
  rw [pow_div_f (ne_of_gt_f hb) L]
  have hbn : b ^ L ≠ 0 := ne_of_gt_f (pow_pos_f hb L)
  have hsum : a ^ L + b ^ L ≠ 0 := ne_of_gt_f (add_pos_f (pow_pos_f ha L) (pow_pos_f hb L))
  have hden : a ^ L / b ^ L + 1 ≠ 0 :=
    ne_of_gt_f (add_pos_f (div_pos_f (pow_pos_f ha L) (pow_pos_f hb L)) OrdField.zero_lt_one)
  grind

/-- Theorem 13 (Exponential Volume Degeneration):
    1 - (a^L - b^L)/(a^L + b^L) = 2 b^L / (a^L + b^L) ≤ 2 (b/a)^L. -/
theorem volume_degeneration_exp {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) (L : Nat) :
    1 - (a ^ L - b ^ L) / (a ^ L + b ^ L) = (2 * b ^ L) / (a ^ L + b ^ L) ∧
    1 - (a ^ L - b ^ L) / (a ^ L + b ^ L) ≤ 2 * (b / a) ^ L := by
  have han : (0 : F) < a ^ L := pow_pos_f ha L
  have hbn : (0 : F) < b ^ L := pow_pos_f hb L
  have hsum : (0 : F) < a ^ L + b ^ L := add_pos_f han hbn
  have hsum_ne : a ^ L + b ^ L ≠ 0 := ne_of_gt_f hsum
  have heq : 1 - (a ^ L - b ^ L) / (a ^ L + b ^ L) = (2 * b ^ L) / (a ^ L + b ^ L) := by grind
  refine ⟨heq, ?_⟩
  rw [heq, pow_div_f (ne_of_gt_f ha) L]
  have e : 2 * (b ^ L / a ^ L) = (2 * b ^ L) / a ^ L := by grind
  rw [e, div_le_div_iff_f hsum han]
  apply le_of_sub_nonneg_f
  have hdiff : 2 * b ^ L * (a ^ L + b ^ L) - 2 * b ^ L * a ^ L = 2 * (b ^ L * b ^ L) := by grind
  rw [hdiff]
  exact mul_nonneg_f (le_of_lt_f two_pos_f) (sq_nonneg_f (b ^ L))

/-- Theorem 14 (Strict Non-Tightness vs. Decoupled Truth):
    For a > b > 0 and L ≥ 2, the exact decoupled subdominant ratio (a - b)/(a + b)
    is strictly smaller than the Birkhoff bound (a^L - b^L)/(a^L + b^L). -/
theorem birkhoff_strictly_worse_than_decoupled {a b : F} (hb : (0 : F) < b) (hab : b < a)
    {L : Nat} (hL : 2 ≤ L) :
    (a - b) / (a + b) < (a ^ L - b ^ L) / (a ^ L + b ^ L) := by
  have ha : (0 : F) < a := OrdField.lt_trans hb hab
  have h1 : (0 : F) < a + b := add_pos_f ha hb
  have h2 : (0 : F) < a ^ L + b ^ L := add_pos_f (pow_pos_f ha L) (pow_pos_f hb L)
  rw [div_lt_div_iff_f h1 h2]
  apply lt_of_sub_pos_f
  have hfact : (a ^ L - b ^ L) * (a + b) - (a - b) * (a ^ L + b ^ L) =
      2 * (b * a ^ L - a * b ^ L) := by grind
  rw [hfact]
  have hLm1 : 1 ≤ L - 1 := by omega
  have hsplit : L = 1 + (L - 1) := by omega
  have hba_lt : b ^ (L - 1) < a ^ (L - 1) := pow_mono_lt_f hb hab (L - 1) hLm1
  have hdiff_eq : b * a ^ L - a * b ^ L = a * b * (a ^ (L - 1) - b ^ (L - 1)) := by
    have haL : a ^ L = a * a ^ (L - 1) := by
      have h := pow_add_f a 1 (L - 1); rw [← hsplit] at h; rw [h]; grind
    have hbL : b ^ L = b * b ^ (L - 1) := by
      have h := pow_add_f b 1 (L - 1); rw [← hsplit] at h; rw [h]; grind
    rw [haL, hbL]; grind
  rw [hdiff_eq]
  exact OrdField.mul_pos two_pos_f (OrdField.mul_pos (OrdField.mul_pos ha hb) (sub_pos_of_lt_f hba_lt))

/-! ## Part 2: Strong-Coupling Saturation Principle -/

/-- Recursive finite sum over all 2^L configurations in Cfg L. -/
def cfgSum : {L : Nat} → (Cfg L → F) → F
  | 0, f => f (fun i => Fin.elim0 i)
  | L + 1, f =>
      cfgSum (fun σ : Cfg L => f (cfgSnoc σ true)) +
      cfgSum (fun σ : Cfg L => f (cfgSnoc σ false))

theorem cfgSum_congr {L : Nat} {f g : Cfg L → F} (h : ∀ σ, f σ = g σ) :
    cfgSum f = cfgSum g := by
  induction L with
  | zero => exact h _
  | succ k ih =>
      simp only [cfgSum]
      rw [ih (fun σ => h (cfgSnoc σ true)), ih (fun σ => h (cfgSnoc σ false))]

theorem cfgSum_add {L : Nat} (f g : Cfg L → F) :
    cfgSum (fun σ => f σ + g σ) = cfgSum f + cfgSum g := by
  induction L with
  | zero => rfl
  | succ k ih => simp only [cfgSum]; rw [ih, ih]; grind

theorem cfgSum_mul_left {L : Nat} (c : F) (f : Cfg L → F) :
    cfgSum (fun σ => c * f σ) = c * cfgSum f := by
  induction L with
  | zero => rfl
  | succ k ih => simp only [cfgSum]; rw [ih, ih]; grind

theorem cfgSum_le {L : Nat} {f g : Cfg L → F} (h : ∀ σ, f σ ≤ g σ) :
    cfgSum f ≤ cfgSum g := by
  induction L with
  | zero => exact h _
  | succ k ih =>
      simp only [cfgSum]
      exact add_le_add_f (ih (fun σ => h (cfgSnoc σ true))) (ih (fun σ => h (cfgSnoc σ false)))

theorem cfgSum_nonneg {L : Nat} {f : Cfg L → F} (h : ∀ σ, (0 : F) ≤ f σ) :
    (0 : F) ≤ cfgSum f := by
  induction L with
  | zero => exact h _
  | succ k ih =>
      simp only [cfgSum]
      exact add_nonneg_f (ih (fun σ => h (cfgSnoc σ true))) (ih (fun σ => h (cfgSnoc σ false)))

theorem cfgSum_pos {L : Nat} {f : Cfg L → F} (h : ∀ σ, (0 : F) < f σ) :
    (0 : F) < cfgSum f := by
  induction L with
  | zero => exact h _
  | succ k ih =>
      simp only [cfgSum]
      exact add_pos_f (ih (fun σ => h (cfgSnoc σ true))) (ih (fun σ => h (cfgSnoc σ false)))

theorem cfgSum_flip_inv {L : Nat} (f : Cfg L → F) :
    cfgSum (fun σ => f (cfgFlip σ)) = cfgSum f := by
  induction L with
  | zero =>
      simp only [cfgSum]
      congr 1; funext i; exact Fin.elim0 i
  | succ k ih =>
      simp only [cfgSum]
      have h1 : (fun σ : Cfg k => f (cfgFlip (cfgSnoc σ true))) =
                (fun σ : Cfg k => f (cfgSnoc (cfgFlip σ) false)) := by
        funext σ; congr 1; funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [cfgFlip, cfgSnoc_last]
        · intro j; simp [cfgFlip, cfgSnoc_castSucc]
      have h2 : (fun σ : Cfg k => f (cfgFlip (cfgSnoc σ false))) =
                (fun σ : Cfg k => f (cfgSnoc (cfgFlip σ) true)) := by
        funext σ; congr 1; funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [cfgFlip, cfgSnoc_last]
        · intro j; simp [cfgFlip, cfgSnoc_castSucc]
      rw [h1, h2, ih (fun σ => f (cfgSnoc σ false)), ih (fun σ => f (cfgSnoc σ true))]
      grind

/-- Helper: snoc splits decoupledKernel cleanly at the last site. -/
theorem decoupledKernel_snoc (a b : F) {L : Nat} (σ τ : Cfg L) (x y : Bool) :
    decoupledKernel a b (L + 1) (cfgSnoc σ x) (cfgSnoc τ y) =
      decoupledKernel a b L σ τ * bondKernel a b x y := by
  unfold decoupledKernel tensorKernel
  simp only [finProd, cfgSnoc_last]
  congr 1
  apply finProd_congr; intro j
  simp [cfgSnoc_castSucc]

/-- Exact row sum of the decoupled kernel: ∑_τ K_L(σ, τ) = (a + b)^L. -/
theorem decoupled_row_sum (a b : F) (L : Nat) (σ : Cfg L) :
    cfgSum (fun τ => decoupledKernel a b L σ τ) = (a + b) ^ L := by
  induction L with
  | zero =>
      simp only [cfgSum, decoupledKernel, tensorKernel, finProd]; grind
  | succ k ih =>
      simp only [cfgSum]
      let σ0 : Cfg k := fun j => σ j.castSucc
      let xl : Bool := σ (Fin.last k)
      have hσ : σ = cfgSnoc σ0 xl := by
        funext i; refine Fin.lastCases ?_ ?_ i
        · simp [σ0, xl, cfgSnoc_last]
        · intro j; simp [σ0, xl, cfgSnoc_castSucc]
      rw [hσ]
      have h1 : cfgSum (fun τ : Cfg k => decoupledKernel a b (k + 1) (cfgSnoc σ0 xl) (cfgSnoc τ true)) =
          (a + b) ^ k * bondKernel a b xl true := by
        have hc : (fun τ : Cfg k => decoupledKernel a b (k + 1) (cfgSnoc σ0 xl) (cfgSnoc τ true)) =
            (fun τ : Cfg k => bondKernel a b xl true * decoupledKernel a b k σ0 τ) := by
          funext τ; rw [decoupledKernel_snoc]; grind
        rw [hc, cfgSum_mul_left, ih σ0]; grind
      have h2 : cfgSum (fun τ : Cfg k => decoupledKernel a b (k + 1) (cfgSnoc σ0 xl) (cfgSnoc τ false)) =
          (a + b) ^ k * bondKernel a b xl false := by
        have hc : (fun τ : Cfg k => decoupledKernel a b (k + 1) (cfgSnoc σ0 xl) (cfgSnoc τ false)) =
            (fun τ : Cfg k => bondKernel a b xl false * decoupledKernel a b k σ0 τ) := by
          funext τ; rw [decoupledKernel_snoc]; grind
        rw [hc, cfgSum_mul_left, ih σ0]; grind
      rw [h1, h2]
      cases xl <;> simp [bondKernel] <;> grind

/-- Lemma 15 (Hyperbolic Convexity Inequality):
    For a > b > 0 and any k ≤ L, a^k b^(L-k) + a^(L-k) b^k ≤ a^L + b^L. -/
theorem hyperbolic_convexity_bound {a b : F} (hb : (0 : F) < b) (hab : b < a)
    {k L : Nat} (hk : k ≤ L) :
    a ^ k * b ^ (L - k) + a ^ (L - k) * b ^ k ≤ a ^ L + b ^ L := by
  apply le_of_sub_nonneg_f
  have ha : (0 : F) < a := OrdField.lt_trans hb hab
  have haL : a ^ L = a ^ k * a ^ (L - k) := by
    have he : L = k + (L - k) := by omega
    have h := pow_add_f a k (L - k); rw [← he] at h; exact h
  have hbL : b ^ L = b ^ k * b ^ (L - k) := by
    have he : L = k + (L - k) := by omega
    have h := pow_add_f b k (L - k); rw [← he] at h; exact h
  have hfact : (a ^ L + b ^ L) - (a ^ k * b ^ (L - k) + a ^ (L - k) * b ^ k) =
      (a ^ k - b ^ k) * (a ^ (L - k) - b ^ (L - k)) := by
    rw [haL, hbL]; grind
  rw [hfact]
  exact mul_nonneg_f
    (sub_nonneg_of_le_f (pow_mono_le_f (le_of_lt_f hb) (le_of_lt_f hab) k))
    (sub_nonneg_of_le_f (pow_mono_le_f (le_of_lt_f hb) (le_of_lt_f hab) (L - k)))

/-- Lemma 16 (Antipodal Pair Sum Bound):
    For every configuration σ ∈ Cfg L, K_L(σ, +) + K_L(σ, -) ≤ a^L + b^L. -/
theorem decoupled_antipodal_sum_le {a b : F} (hb : (0 : F) < b) (hab : b < a)
    (L : Nat) (σ : Cfg L) :
    decoupledKernel a b L σ (cfgPlus L) + decoupledKernel a b L σ (cfgMinus L) ≤ a ^ L + b ^ L := by
  -- Prove by counting true spins k ≤ L so K(σ, +) = a^k b^(L-k) and K(σ, -) = b^k a^(L-k)
  have hcount : ∀ {m : Nat} (s : Cfg m), ∃ k : Nat, k ≤ m ∧
      decoupledKernel a b m s (cfgPlus m) = a ^ k * b ^ (m - k) ∧
      decoupledKernel a b m s (cfgMinus m) = a ^ (m - k) * b ^ k := by
    intro m; induction m with
    | zero =>
        intro s; refine ⟨0, Nat.le_refl 0, ?_, ?_⟩ <;>
        · simp only [decoupledKernel, tensorKernel, finProd]; grind
    | succ r ihr =>
        intro s
        obtain ⟨k, hk, hp, hm⟩ := ihr (fun j => s j.castSucc)
        have hsnoc : s = cfgSnoc (fun j => s j.castSucc) (s (Fin.last r)) := by
          exact cfg_eq_snoc s
        have hplus : cfgPlus (r + 1) = cfgSnoc (cfgPlus r) true := by
          funext i; refine Fin.lastCases ?_ ?_ i
          · simp [cfgPlus, cfgSnoc_last]
          · intro j; simp [cfgPlus, cfgSnoc_castSucc]
        have hminus : cfgMinus (r + 1) = cfgSnoc (cfgMinus r) false := by
          funext i; refine Fin.lastCases ?_ ?_ i
          · simp [cfgMinus, cfgSnoc_last]
          · intro j; simp [cfgMinus, cfgSnoc_castSucc]
        cases hlast : s (Fin.last r)
        · refine ⟨k, by omega, ?_, ?_⟩
          · rw [hsnoc, hlast, hplus, decoupledKernel_snoc, hp]
            simp [bondKernel]
            have he : r + 1 - k = (r - k) + 1 := by omega
            rw [he, Lean.Grind.Semiring.pow_succ]; grind
          · rw [hsnoc, hlast, hminus, decoupledKernel_snoc, hm]
            simp [bondKernel]
            have he : r + 1 - k = (r - k) + 1 := by omega
            rw [he, Lean.Grind.Semiring.pow_succ]; grind
        · refine ⟨k + 1, by omega, ?_, ?_⟩
          · rw [hsnoc, hlast, hplus, decoupledKernel_snoc, hp]
            simp [bondKernel]
            rw [Lean.Grind.Semiring.pow_succ]; grind
          · rw [hsnoc, hlast, hminus, decoupledKernel_snoc, hm]
            simp [bondKernel]
            rw [Lean.Grind.Semiring.pow_succ]; grind
  obtain ⟨k, hk, hp, hm⟩ := hcount σ
  rw [hp, hm]
  exact hyperbolic_convexity_bound hb hab hk

/-- Kronecker-delta extraction from cfgSum. -/
theorem cfgSum_ite_eq {L : Nat} (f : Cfg L → F) (τ0 : Cfg L) :
    cfgSum (fun τ => if τ = τ0 then f τ else 0) = f τ0 := by
  induction L with
  | zero =>
      simp only [cfgSum]
      have heq : (fun i : Fin 0 => Fin.elim0 i) = τ0 := by funext i; exact Fin.elim0 i
      simp [heq]
  | succ k ih =>
      simp only [cfgSum]
      let τp : Cfg k := fun j => τ0 j.castSucc
      let tl : Bool := τ0 (Fin.last k)
      have hτ : τ0 = cfgSnoc τp tl := by
        exact cfg_eq_snoc τ0
      have hzero : ∀ {m : Nat} (g : Cfg m → F), (∀ x, g x = 0) → cfgSum g = 0 := by
        intro m; induction m with
        | zero => intro g hg; exact hg _
        | succ r ihr => intro g hg; simp only [cfgSum]; rw [ihr _ (fun x => hg _), ihr _ (fun x => hg _)]; grind
      cases htl : tl
      · have h1 : cfgSum (fun σ : Cfg k => if cfgSnoc σ true = τ0 then f (cfgSnoc σ true) else 0) = 0 := by
          apply hzero; intro σ
          have hne : cfgSnoc σ true ≠ τ0 := by
            intro h
            have := congrFun h (Fin.last k)
            rw [cfgSnoc_last] at this
            have : true = false := this.trans (by dsimp [tl] at htl; exact htl)
            exact Bool.noConfusion this
          simp [hne]
        have h2 : (fun σ : Cfg k => if cfgSnoc σ false = τ0 then f (cfgSnoc σ false) else 0) =
            (fun σ : Cfg k => if σ = τp then f (cfgSnoc σ false) else 0) := by
          funext σ
          by_cases h : σ = τp
          · subst h; rw [hτ, htl]; simp
          · have hne : cfgSnoc σ false ≠ τ0 := by
              intro heq; apply h; funext j
              have := congrFun heq j.castSucc; simp [cfgSnoc_castSucc] at this; exact this
            simp [h, hne]
        rw [h1, h2, ih (fun σ => f (cfgSnoc σ false)) τp, hτ, htl]; grind
      · have h2 : cfgSum (fun σ : Cfg k => if cfgSnoc σ false = τ0 then f (cfgSnoc σ false) else 0) = 0 := by
          apply hzero; intro σ
          have hne : cfgSnoc σ false ≠ τ0 := by
            intro h
            have := congrFun h (Fin.last k)
            rw [cfgSnoc_last] at this
            have : false = true := this.trans (by dsimp [tl] at htl; exact htl)
            exact Bool.noConfusion this
          simp [hne]
        have h1 : (fun σ : Cfg k => if cfgSnoc σ true = τ0 then f (cfgSnoc σ true) else 0) =
            (fun σ : Cfg k => if σ = τp then f (cfgSnoc σ true) else 0) := by
          funext σ
          by_cases h : σ = τp
          · subst h; rw [hτ, htl]; simp
          · have hne : cfgSnoc σ true ≠ τ0 := by
              intro heq; apply h; funext j
              have := congrFun heq j.castSucc; simp [cfgSnoc_castSucc] at this; exact this
            simp [h, hne]
        rw [h2, h1, ih (fun σ => f (cfgSnoc σ true)) τp, hτ, htl]; grind

theorem decoupled_diag_plus_minus (a b : F) (L : Nat) :
    decoupledKernel a b L (cfgPlus L) (cfgPlus L) = a ^ L ∧
    decoupledKernel a b L (cfgMinus L) (cfgMinus L) = a ^ L ∧
    decoupledKernel a b L (cfgPlus L) (cfgMinus L) = b ^ L ∧
    decoupledKernel a b L (cfgMinus L) (cfgPlus L) = b ^ L := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [decoupledKernel, tensorKernel, cfgPlus, cfgMinus, bondKernel]; simp
    exact finProd_const _

/-- Theorem 17 (Strong-Coupling Odd-Sector Rayleigh Quotient Identity):
    For L ≥ 1 and ANY symmetrized kernel S_s with s(+) = s(-) = 1,
    the Z_2-odd test vector u_- = e_+ - e_- satisfies <u_-, S_s u_-> / <u_-, u_-> = a^L - b^L. -/
theorem strong_coupling_odd_rayleigh {a b : F} {L : Nat} (hL : 1 ≤ L)
    (s : Cfg L → F) (hsP : s (cfgPlus L) = 1) (hsM : s (cfgMinus L) = 1) :
    let u : Cfg L → F := fun σ => (if σ = cfgPlus L then 1 else 0) - (if σ = cfgMinus L then 1 else 0)
    let num := cfgSum (fun σ => u σ * cfgSum (fun τ => symCoupledKernel a b L s σ τ * u τ))
    let den := cfgSum (fun σ => u σ * u σ)
    num / den = a ^ L - b ^ L := by
  intro u num den
  have hne : cfgPlus L ≠ cfgMinus L := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp [cfgPlus, cfgMinus] at this
  have hact : ∀ σ, cfgSum (fun τ => symCoupledKernel a b L s σ τ * u τ) =
      symCoupledKernel a b L s σ (cfgPlus L) - symCoupledKernel a b L s σ (cfgMinus L) := by
    intro σ
    have hsplit : (fun τ => symCoupledKernel a b L s σ τ * u τ) =
        (fun τ => (if τ = cfgPlus L then symCoupledKernel a b L s σ τ else 0) +
                  (if τ = cfgMinus L then -symCoupledKernel a b L s σ τ else 0)) := by
      funext τ; dsimp [u]
      by_cases h1 : τ = cfgPlus L
      · subst h1; simp only [↓reduceIte, hne]; grind
      · by_cases h2 : τ = cfgMinus L
        · subst h2; simp only [h1, ↓reduceIte]; grind
        · simp only [h1, h2, ↓reduceIte]; grind
    rw [hsplit, cfgSum_add, cfgSum_ite_eq, cfgSum_ite_eq]; grind
  have hnum : num = 2 * (a ^ L - b ^ L) := by
    dsimp [num]
    have hsplit : (fun σ => u σ * cfgSum (fun τ => symCoupledKernel a b L s σ τ * u τ)) =
        (fun σ => (if σ = cfgPlus L then symCoupledKernel a b L s σ (cfgPlus L) - symCoupledKernel a b L s σ (cfgMinus L) else 0) +
                  (if σ = cfgMinus L then -(symCoupledKernel a b L s σ (cfgPlus L) - symCoupledKernel a b L s σ (cfgMinus L)) else 0)) := by
      funext σ; rw [hact σ]; dsimp [u]
      by_cases h1 : σ = cfgPlus L
      · subst h1; simp only [↓reduceIte, hne]; grind
      · by_cases h2 : σ = cfgMinus L
        · subst h2; simp only [h1, ↓reduceIte]; grind
        · simp only [h1, h2, ↓reduceIte]; grind
    rw [hsplit, cfgSum_add, cfgSum_ite_eq, cfgSum_ite_eq]
    obtain ⟨hpp, hmm, hpm, hmp⟩ := decoupled_diag_plus_minus a b L
    unfold symCoupledKernel
    rw [hsP, hsM, hpp, hmm, hpm, hmp]; grind
  have hden : den = 2 := by
    dsimp [den]
    have hsplit : (fun σ => u σ * u σ) =
        (fun σ => (if σ = cfgPlus L then (1 : F) else 0) + (if σ = cfgMinus L then (1 : F) else 0)) := by
      funext σ; dsimp [u]
      by_cases h1 : σ = cfgPlus L
      · subst h1; simp only [↓reduceIte, hne]; grind
      · by_cases h2 : σ = cfgMinus L
        · subst h2; simp only [h1, ↓reduceIte]; grind
        · simp only [h1, h2, ↓reduceIte]; grind
    rw [hsplit, cfgSum_add, cfgSum_ite_eq, cfgSum_ite_eq]; grind
  rw [hnum, hden]
  have h2ne : (2 : F) ≠ 0 := ne_of_gt_f two_pos_f
  grind

/-- Theorem 18 (Strong-Coupling Row-Sum Upper Bound):
    If w(+) = w(-) = 1 and 0 < w(τ) ≤ ε for all τ ∉ {+, -}, then EVERY row sum
    ∑_τ K_L(σ, τ) w(τ) is bounded above by a^L + b^L + ε (a + b)^L. -/
theorem strong_coupling_row_sum_upper {a b ε : F} (hb : (0 : F) < b) (hab : b < a)
    (hε : (0 : F) < ε) {L : Nat} (hL : 1 ≤ L)
    (w : Cfg L → F) (hwP : w (cfgPlus L) = 1) (hwM : w (cfgMinus L) = 1)
    (hwRest : ∀ τ, τ ≠ cfgPlus L → τ ≠ cfgMinus L → w τ ≤ ε)
    (σ : Cfg L) :
    cfgSum (fun τ => decoupledKernel a b L σ τ * w τ) ≤ a ^ L + b ^ L + ε * (a + b) ^ L := by
  have ha : (0 : F) < a := OrdField.lt_trans hb hab
  have hne : cfgPlus L ≠ cfgMinus L := by
    intro h; have := congrFun h ⟨0, by omega⟩; simp [cfgPlus, cfgMinus] at this
  have hdom : ∀ τ, decoupledKernel a b L σ τ * w τ ≤
      (if τ = cfgPlus L then decoupledKernel a b L σ τ else 0) +
      (if τ = cfgMinus L then decoupledKernel a b L σ τ else 0) +
      ε * decoupledKernel a b L σ τ := by
    intro τ
    have hKpos := decoupledKernel_pos ha hb L σ τ
    have hεK : (0 : F) ≤ ε * decoupledKernel a b L σ τ := le_of_lt_f (OrdField.mul_pos hε hKpos)
    by_cases h1 : τ = cfgPlus L
    · subst h1; simp only [↓reduceIte, hne, hwP]
      have h := add_le_add_left_f hεK (decoupledKernel a b L σ (cfgPlus L))
      have e1 : decoupledKernel a b L σ (cfgPlus L) * 1 = decoupledKernel a b L σ (cfgPlus L) + 0 := by grind
      have e2 : decoupledKernel a b L σ (cfgPlus L) + 0 + ε * decoupledKernel a b L σ (cfgPlus L) =
          decoupledKernel a b L σ (cfgPlus L) + ε * decoupledKernel a b L σ (cfgPlus L) := by grind
      rw [e1, e2]; exact h
    · by_cases h2 : τ = cfgMinus L
      · subst h2; simp only [h1, ↓reduceIte, hwM]
        have h := add_le_add_left_f hεK (decoupledKernel a b L σ (cfgMinus L))
        have e1 : decoupledKernel a b L σ (cfgMinus L) * 1 = decoupledKernel a b L σ (cfgMinus L) + 0 := by grind
        have e2 : 0 + decoupledKernel a b L σ (cfgMinus L) + ε * decoupledKernel a b L σ (cfgMinus L) =
            decoupledKernel a b L σ (cfgMinus L) + ε * decoupledKernel a b L σ (cfgMinus L) := by grind
        rw [e1, e2]; exact h
      · simp only [h1, h2, ↓reduceIte]
        have hle := mul_le_mul_of_nonneg_left_f (hwRest τ h1 h2) (le_of_lt_f hKpos)
        have e : (0 : F) + 0 + ε * decoupledKernel a b L σ τ = decoupledKernel a b L σ τ * ε := by grind
        rw [e]; exact hle
  have hsum := cfgSum_le hdom
  rw [cfgSum_add, cfgSum_add, cfgSum_ite_eq, cfgSum_ite_eq, cfgSum_mul_left, decoupled_row_sum] at hsum
  exact le_trans_f hsum (add_le_add_right_f (decoupled_antipodal_sum_le hb hab L σ) _)

/-- Theorem 19 (Strong-Coupling Saturation Theorem — Blindness Forces Volume Degeneration):
    For every L ≥ 1, a > b > 0, and every tolerance δ > 0, there exists ε > 0 such that
    the ratio lower bound (a^L - b^L)/(a^L + b^L + ε (a+b)^L) strictly exceeds
    κ(K_L) - δ = (a^L - b^L)/(a^L + b^L) - δ.
    Hence NO weight-blind functional can bound ρ(D_w K_L) below (a^L - b^L)/(a^L + b^L). -/
theorem strong_coupling_saturation_sharp {a b δ : F} (hb : (0 : F) < b) (hab : b < a)
    (hδ : (0 : F) < δ) (L : Nat) :
    ∃ ε : F, (0 : F) < ε ∧
      (a ^ L - b ^ L) / (a ^ L + b ^ L) - δ < (a ^ L - b ^ L) / (a ^ L + b ^ L + ε * (a + b) ^ L) := by
  have ha : (0 : F) < a := OrdField.lt_trans hb hab
  have hS : (0 : F) < a ^ L + b ^ L := add_pos_f (pow_pos_f ha L) (pow_pos_f hb L)
  have hZ : (0 : F) < (a + b) ^ L := pow_pos_f (add_pos_f ha hb) L
  -- Choose ε = δ * (a^L + b^L) / (2 * (a+b)^L) > 0
  let ε : F := (δ * (a ^ L + b ^ L)) / (2 * (a + b) ^ L)
  have hε : (0 : F) < ε := div_pos_f (OrdField.mul_pos hδ hS) (OrdField.mul_pos two_pos_f hZ)
  refine ⟨ε, hε, ?_⟩
  have hD : (0 : F) < a ^ L + b ^ L + ε * (a + b) ^ L := add_pos_f hS (OrdField.mul_pos hε hZ)
  -- Check: (a^L - b^L)/(S) - (a^L - b^L)/(S + ε Z) = (a^L - b^L) * ε Z / (S * (S + ε Z)) < ε Z / S = δ / 2 < δ!
  have hnum_le : a ^ L - b ^ L ≤ a ^ L + b ^ L := by
    apply le_of_sub_nonneg_f
    have e : (a ^ L + b ^ L) - (a ^ L - b ^ L) = 2 * b ^ L := by grind
    rw [e]; exact le_of_lt_f (OrdField.mul_pos two_pos_f (pow_pos_f hb L))
  have hnum_nonneg : (0 : F) ≤ a ^ L - b ^ L :=
    sub_nonneg_of_le_f (pow_mono_le_f (le_of_lt_f hb) (le_of_lt_f hab) L)
  have hεZ : ε * (a + b) ^ L = (δ * (a ^ L + b ^ L)) / 2 := by
    dsimp [ε]
    have hZne : (a + b) ^ L ≠ 0 := ne_of_gt_f hZ
    have h2ne : (2 : F) ≠ 0 := ne_of_gt_f two_pos_f
    grind
  apply lt_of_sub_pos_f
  have hS_ne : a ^ L + b ^ L ≠ 0 := ne_of_gt_f hS
  have hD_ne : a ^ L + b ^ L + ε * (a + b) ^ L ≠ 0 := ne_of_gt_f hD
  have hrew : (a ^ L - b ^ L) / (a ^ L + b ^ L + ε * (a + b) ^ L) -
      ((a ^ L - b ^ L) / (a ^ L + b ^ L) - δ) =
      (δ * ((a ^ L + b ^ L) * (a ^ L + b ^ L + ε * (a + b) ^ L)) -
        (a ^ L - b ^ L) * (ε * (a + b) ^ L)) /
      ((a ^ L + b ^ L) * (a ^ L + b ^ L + ε * (a + b) ^ L)) := by grind
  rw [hrew]
  apply div_pos_f _ (OrdField.mul_pos hS hD)
  apply sub_pos_of_lt_f
  -- Show (a^L - b^L) * (ε Z) ≤ S * (ε Z) = S * (δ S / 2) < δ * S * (S + ε Z)
  have h1 : (a ^ L - b ^ L) * (ε * (a + b) ^ L) ≤ (a ^ L + b ^ L) * (ε * (a + b) ^ L) :=
    mul_le_mul_of_nonneg_right_f hnum_le (le_of_lt_f (OrdField.mul_pos hε hZ))
  have h2 : (a ^ L + b ^ L) * (ε * (a + b) ^ L) < δ * ((a ^ L + b ^ L) * (a ^ L + b ^ L + ε * (a + b) ^ L)) := by
    rw [hεZ]
    have h2ne : (2 : F) ≠ 0 := ne_of_gt_f two_pos_f
    apply lt_of_sub_pos_f
    have hexp : δ * ((a ^ L + b ^ L) * (a ^ L + b ^ L + δ * (a ^ L + b ^ L) / 2)) -
        (a ^ L + b ^ L) * (δ * (a ^ L + b ^ L) / 2) =
        (δ * ((a ^ L + b ^ L) * (a ^ L + b ^ L)) * (1 + δ)) / 2 := by grind
    rw [hexp]
    exact div_pos_f
      (OrdField.mul_pos (OrdField.mul_pos hδ (OrdField.mul_pos hS hS)) (add_pos_f OrdField.zero_lt_one hδ))
      two_pos_f
  exact lt_of_le_of_lt_f h1 h2

/-! ## Part 3: Exact m-Step Decoupled Power & Algebraic Logarithmic Blocking Wall -/

/-- Exact m-th power entries of the 1-site bond kernel k_{a,b}:
    a_m = ((a+b)^m + (a-b)^m)/2, b_m = ((a+b)^m - (a-b)^m)/2. -/
def bondPowDiag (a b : F) (m : Nat) : F := ((a + b) ^ m + (a - b) ^ m) / 2
def bondPowOff  (a b : F) (m : Nat) : F := ((a + b) ^ m - (a - b) ^ m) / 2

/-- Recursive m-th matrix power of the 2x2 bond kernel k_{a,b}. -/
def bondKernelPow (a b : F) : Nat → Bool → Bool → F
  | 0, s, t => if s == t then 1 else 0
  | m + 1, s, t =>
      bondKernelPow a b m s true * bondKernel a b true t +
      bondKernelPow a b m s false * bondKernel a b false t

/-- Theorem 20 (Closed-Form m-th Power of the 1-Site Bond Kernel):
    For all m ≥ 1, k_{a,b}^m = k_{a_m, b_m} with a_m > b_m > 0 and a_m / b_m = (1 + r^m)/(1 - r^m). -/
theorem bondKernelPow_eq (a b : F) (m : Nat) (s t : Bool) :
    bondKernelPow a b m s t = bondKernel (bondPowDiag a b m) (bondPowOff a b m) s t := by
  have h2ne : (2 : F) ≠ 0 := ne_of_gt_f two_pos_f
  induction m generalizing s t with
  | zero =>
      unfold bondKernelPow bondKernel bondPowDiag bondPowOff
      cases s <;> cases t <;> simp <;> grind
  | succ k ih =>
      unfold bondKernelPow
      rw [ih s true, ih s false]
      unfold bondKernel bondPowDiag bondPowOff
      cases s <;> cases t <;>
        simp <;>
      · have e1 : (a + b) ^ (k + 1) = (a + b) ^ k * (a + b) := Lean.Grind.Semiring.pow_succ (a + b) k
        have e2 : (a - b) ^ (k + 1) = (a - b) ^ k * (a - b) := Lean.Grind.Semiring.pow_succ (a - b) k
        rw [e1, e2]; grind

theorem bondPow_pos_and_ratio {a b : F} (hb : (0 : F) < b) (hab : b < a) {m : Nat} (hm : 1 ≤ m) :
    let r := (a - b) / (a + b)
    (0 : F) < bondPowOff a b m ∧
    bondPowOff a b m < bondPowDiag a b m ∧
    bondPowDiag a b m / bondPowOff a b m = (1 + r ^ m) / (1 - r ^ m) := by
  intro r
  have ha : (0 : F) < a := OrdField.lt_trans hb hab
  have hsum : (0 : F) < a + b := add_pos_f ha hb
  have hdiff : (0 : F) < a - b := sub_pos_of_lt_f hab
  have hlt : a - b < a + b := by
    apply lt_of_sub_pos_f
    have e : (a + b) - (a - b) = 2 * b := by grind
    rw [e]; exact OrdField.mul_pos two_pos_f hb
  have hpow_lt : (a - b) ^ m < (a + b) ^ m := pow_mono_lt_f hdiff hlt m hm
  have hbm : (0 : F) < bondPowOff a b m := div_pos_f (sub_pos_of_lt_f hpow_lt) two_pos_f
  have ham_gt : bondPowOff a b m < bondPowDiag a b m := by
    unfold bondPowOff bondPowDiag
    apply lt_of_sub_pos_f
    have h2ne : (2 : F) ≠ 0 := ne_of_gt_f two_pos_f
    have e : ((a + b) ^ m + (a - b) ^ m) / 2 - ((a + b) ^ m - (a - b) ^ m) / 2 = (a - b) ^ m := by grind
    rw [e]; exact pow_pos_f hdiff m
  refine ⟨hbm, ham_gt, ?_⟩
  unfold bondPowDiag bondPowOff
  dsimp [r]
  rw [pow_div_f (ne_of_gt_f hsum) m]
  have h2ne : (2 : F) ≠ 0 := ne_of_gt_f two_pos_f
  have hsp : (a + b) ^ m ≠ 0 := ne_of_gt_f (pow_pos_f hsum m)
  have hsub_ne : (a + b) ^ m - (a - b) ^ m ≠ 0 := ne_of_gt_f (sub_pos_of_lt_f hpow_lt)
  have h1mr : 1 - (a - b) ^ m / (a + b) ^ m ≠ 0 := by
    intro h; have : (a + b) ^ m - (a - b) ^ m = 0 := by grind
    exact hsub_ne this
  grind

/-- Theorem 21 (Exact m-Step Decoupled Diameter & Algebraic Logarithmic Blocking Wall):
    For 0 < r < 1 (where r = (a-b)/(a+b)), L ≥ 1, m ≥ 1:
      (i)  ((1 + r^m)/(1 - r^m))^L ≥ 1 + 2 L r^m,
      (ii) κ_m(L) := ((1+r^m)^L - (1-r^m)^L)/((1+r^m)^L + (1-r^m)^L) ≥ (L r^m)/(1 + L r^m),
      (iii) 1 - κ_m(L) ≤ 2 ((1 - r^m)/(1 + r^m))^L,
      (iv) If κ_m(L) ≤ (c - 1)/(c + 1) for c > 1, then necessarily 2 L r^m ≤ c - 1. -/
theorem multistep_blocking_wall {r : F} (hr0 : (0 : F) < r) (hr1 : r < 1)
    (L : Nat) {m : Nat} (hm : 1 ≤ m) :
    let rm := r ^ m
    let R := ((1 + rm) / (1 - rm)) ^ L
    let km := ((1 + rm) ^ L - (1 - rm) ^ L) / ((1 + rm) ^ L + (1 - rm) ^ L)
    (1 : F) + 2 * natF L * rm ≤ R ∧
    (natF L * rm) / (1 + natF L * rm) ≤ km ∧
    1 - km ≤ 2 * ((1 - rm) / (1 + rm)) ^ L ∧
    (∀ c : F, (1 : F) < c → km ≤ (c - 1) / (c + 1) → 2 * natF L * rm ≤ c - 1) := by
  intro rm R km
  have hrm_pos : (0 : F) < rm := pow_pos_f hr0 m
  have hrm_lt1 : rm < 1 := by
    have h1 : ∀ k : Nat, (1 : F) ^ k = 1 := fun k => by
      induction k with
      | zero => exact Lean.Grind.Semiring.pow_zero (1 : F)
      | succ p ihp => rw [Lean.Grind.Semiring.pow_succ, ihp]; grind
    rw [← h1 m]; exact pow_mono_lt_f hr0 hr1 m hm
  have h1m_pos : (0 : F) < 1 - rm := sub_pos_of_lt_f hrm_lt1
  have h1p_pos : (0 : F) < 1 + rm := add_pos_f OrdField.zero_lt_one hrm_pos
  have hratio_ge : 1 + 2 * rm ≤ (1 + rm) / (1 - rm) := by
    rw [le_div_iff_f h1m_pos]
    apply le_of_sub_nonneg_f
    have e : (1 + rm) - (1 + 2 * rm) * (1 - rm) = 2 * (rm * rm) := by grind
    rw [e]; exact mul_nonneg_f (le_of_lt_f two_pos_f) (sq_nonneg_f rm)
  have hR_ge : (1 : F) + 2 * natF L * rm ≤ R := by
    have hbern := bernoulli_ineq_f (le_of_lt_f (OrdField.mul_pos two_pos_f hrm_pos)) L
    have hpow := pow_mono_le_f (le_of_lt_f (add_pos_f OrdField.zero_lt_one (OrdField.mul_pos two_pos_f hrm_pos))) hratio_ge L
    have e : (1 : F) + natF L * (2 * rm) = 1 + 2 * natF L * rm := by grind
    rw [e] at hbern
    exact le_trans_f hbern hpow
  have hkm_eq : km = (R - 1) / (R + 1) := by
    dsimp [km, R]
    exact (birkhoff_contraction_factor_eq h1p_pos h1m_pos L).symm
  have hR_pos : (0 : F) < R := pow_pos_f (div_pos_f h1p_pos h1m_pos) L
  have hRp1 : (0 : F) < R + 1 := add_pos_f hR_pos OrdField.zero_lt_one
  -- Monotonicity of (x - 1)/(x + 1): for x, y > 0, (x-1)/(x+1) ≤ (y-1)/(y+1) ↔ x ≤ y
  have hmono_cayley : ∀ {x y : F}, (0 : F) < x + 1 → (0 : F) < y + 1 →
      ((x - 1) / (x + 1) ≤ (y - 1) / (y + 1) ↔ x ≤ y) := by
    intro x y hx hy
    rw [div_le_div_iff_f hx hy]
    constructor
    · intro h; apply le_of_sub_nonneg_f
      have hsub := sub_nonneg_of_le_f h
      have e : (y - 1) * (x + 1) - (x - 1) * (y + 1) = 2 * (y - x) := by grind
      rw [e] at hsub
      have h2 := mul_le_mul_of_nonneg_right_f hsub (le_of_lt_f (inv_pos_f two_pos_f))
      have h2ne : (2 : F) ≠ 0 := ne_of_gt_f two_pos_f
      have e1 : (0 : F) * (2 : F)⁻¹ = 0 := by grind
      have e2 : 2 * (y - x) * (2 : F)⁻¹ = y - x := by grind
      rw [e1, e2] at h2; exact h2
    · intro h; apply le_of_sub_nonneg_f
      have e : (y - 1) * (x + 1) - (x - 1) * (y + 1) = 2 * (y - x) := by grind
      rw [e]; exact mul_nonneg_f (le_of_lt_f two_pos_f) (sub_nonneg_of_le_f h)
  refine ⟨hR_ge, ?_, ?_, ?_⟩
  · -- km ≥ (L r^m)/(1 + L r^m) = ((1 + 2 L r^m) - 1)/((1 + 2 L r^m) + 1)
    rw [hkm_eq]
    have hLrm_nonneg : (0 : F) ≤ natF L * rm := mul_nonneg_f (natF_nonneg L) (le_of_lt_f hrm_pos)
    have hden_pos : (0 : F) < 1 + natF L * rm := by
      have h := add_le_add_left_f hLrm_nonneg 1
      have e : (1 : F) + 0 = 1 := by grind
      rw [e] at h; exact lt_of_lt_of_le_f OrdField.zero_lt_one h
    have h2den_pos : (0 : F) < (1 + 2 * natF L * rm) + 1 := by
      have e : (1 + 2 * natF L * rm) + 1 = 2 * (1 + natF L * rm) := by grind
      rw [e]; exact OrdField.mul_pos two_pos_f hden_pos
    have hlhs_eq : (natF L * rm) / (1 + natF L * rm) =
        ((1 + 2 * natF L * rm) - 1) / ((1 + 2 * natF L * rm) + 1) := by
      have hne1 : 1 + natF L * rm ≠ 0 := ne_of_gt_f hden_pos
      have hne2 : (1 + 2 * natF L * rm) + 1 ≠ 0 := ne_of_gt_f h2den_pos
      grind
    rw [hlhs_eq]
    exact (hmono_cayley h2den_pos hRp1).mpr hR_ge
  · -- 1 - km ≤ 2 ((1 - rm)/(1 + rm))^L
    exact (volume_degeneration_exp h1p_pos h1m_pos L).2
  · -- If km ≤ (c-1)/(c+1) with c > 1, then R ≤ c, hence 1 + 2 L rm ≤ c
    intro c hc1 hkm_le
    rw [hkm_eq] at hkm_le
    have hcp1 : (0 : F) < c + 1 := add_pos_f (OrdField.lt_trans OrdField.zero_lt_one hc1) OrdField.zero_lt_one
    have hR_le_c : R ≤ c := (hmono_cayley hRp1 hcp1).mp hkm_le
    have h12 : 1 + 2 * natF L * rm ≤ c := le_trans_f hR_ge hR_le_c
    apply le_of_sub_nonneg_f
    have hsub := sub_nonneg_of_le_f h12
    have e : (c - 1) - 2 * natF L * rm = c - (1 + 2 * natF L * rm) := by grind
    rw [e]; exact hsub

/-! ## Part 4: Step-2 Coupling Awakening & General-L Open-Chain Ferromagnetic Worsening -/

/-- Theorem 22 (Exact Antipodal Product Identity):
    For EVERY configuration ρ ∈ Cfg L, K_L(+, ρ) * K_L(ρ, -) = (a * b)^L identically! -/
theorem decoupled_antipodal_product_const (a b : F) (L : Nat) (ρ : Cfg L) :
    decoupledKernel a b L (cfgPlus L) ρ * decoupledKernel a b L ρ (cfgMinus L) = (a * b) ^ L := by
  unfold decoupledKernel tensorKernel cfgPlus cfgMinus
  rw [← finProd_mul, ← finProd_const]
  apply finProd_congr; intro j
  unfold bondKernel
  cases ρ j <;> simp <;> grind

/-- Two-step matrix product entry of T_w = D_w K_L. -/
def coupledKernelSq (a b : F) (L : Nat) (w : Cfg L → F) (σ τ : Cfg L) : F :=
  cfgSum (fun ρ => coupledKernel a b L w σ ρ * coupledKernel a b L w ρ τ)

/-- Theorem 23 (Step-2 Coupling Awakening Identity):
    For ANY Z_2-flip-invariant positive weight w (w(flip ρ) = w(ρ)) and a, b > 0,
    the antipodal cross-ratio of T_w^2 equals the exact squared slice expectation
      R_{T_w^2}(+, -; +, -) = ( ∑_ρ w(ρ) K_L(+, ρ)^2 / ((ab)^L ∑_ρ w(ρ)) )^2. -/
theorem step2_antipodal_expectation_identity {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b)
    (L : Nat) (w : Cfg L → F) (hw : ∀ σ, (0 : F) < w σ)
    (hflip : ∀ σ, w (cfgFlip σ) = w σ) :
    crossRatio (coupledKernelSq a b L w) (cfgPlus L) (cfgMinus L) (cfgPlus L) (cfgMinus L) =
      (cfgSum (fun ρ => w ρ * (decoupledKernel a b L (cfgPlus L) ρ) ^ 2) /
        ((a * b) ^ L * cfgSum w)) ^ 2 := by
  have hflipK : ∀ σ τ, decoupledKernel a b L (cfgFlip σ) (cfgFlip τ) = decoupledKernel a b L σ τ := by
    intro σ τ; unfold decoupledKernel tensorKernel cfgFlip
    apply finProd_congr; intro j; unfold bondKernel
    cases σ j <;> cases τ j <;> simp
  have hsymK : ∀ σ τ, decoupledKernel a b L σ τ = decoupledKernel a b L τ σ := by
    intro σ τ; unfold decoupledKernel tensorKernel
    apply finProd_congr; intro j; unfold bondKernel
    cases σ j <;> cases τ j <;> simp
  have hPM_eq : cfgFlip (cfgPlus L) = cfgMinus L := by funext i; rfl
  have hMP_eq : cfgFlip (cfgMinus L) = cfgPlus L := by funext i; rfl
  have hPP : coupledKernelSq a b L w (cfgPlus L) (cfgPlus L) =
      w (cfgPlus L) * cfgSum (fun ρ => w ρ * (decoupledKernel a b L (cfgPlus L) ρ) ^ 2) := by
    unfold coupledKernelSq coupledKernel
    rw [← cfgSum_mul_left]
    apply cfgSum_congr; intro ρ; rw [hsymK ρ (cfgPlus L)]; grind
  have hMM : coupledKernelSq a b L w (cfgMinus L) (cfgMinus L) =
      w (cfgMinus L) * cfgSum (fun ρ => w ρ * (decoupledKernel a b L (cfgPlus L) ρ) ^ 2) := by
    unfold coupledKernelSq coupledKernel
    have h1 : cfgSum (fun ρ => w (cfgMinus L) * decoupledKernel a b L (cfgMinus L) ρ *
        (w ρ * decoupledKernel a b L ρ (cfgMinus L))) =
      w (cfgMinus L) * cfgSum (fun ρ => w ρ * (decoupledKernel a b L (cfgMinus L) ρ) ^ 2) := by
      rw [← cfgSum_mul_left]
      apply cfgSum_congr; intro ρ; rw [hsymK ρ (cfgMinus L)]; grind
    rw [h1]
    congr 1
    rw [← cfgSum_flip_inv (fun ρ => w ρ * (decoupledKernel a b L (cfgMinus L) ρ) ^ 2)]
    apply cfgSum_congr; intro ρ
    rw [hflip ρ, ← hPM_eq, hflipK (cfgPlus L) ρ]
  have hPM : coupledKernelSq a b L w (cfgPlus L) (cfgMinus L) =
      w (cfgPlus L) * ((a * b) ^ L * cfgSum w) := by
    unfold coupledKernelSq coupledKernel
    rw [← cfgSum_mul_left, ← cfgSum_mul_left]
    apply cfgSum_congr; intro ρ
    have hp := decoupled_antipodal_product_const a b L ρ
    have e : w (cfgPlus L) * decoupledKernel a b L (cfgPlus L) ρ *
        (w ρ * decoupledKernel a b L ρ (cfgMinus L)) =
        w (cfgPlus L) * ((decoupledKernel a b L (cfgPlus L) ρ * decoupledKernel a b L ρ (cfgMinus L)) * w ρ) := by grind
    rw [e, hp]
  have hMP : coupledKernelSq a b L w (cfgMinus L) (cfgPlus L) =
      w (cfgMinus L) * ((a * b) ^ L * cfgSum w) := by
    unfold coupledKernelSq coupledKernel
    rw [← cfgSum_mul_left, ← cfgSum_mul_left]
    apply cfgSum_congr; intro ρ
    have hp := decoupled_antipodal_product_const a b L ρ
    rw [hsymK (cfgMinus L) ρ, hsymK ρ (cfgPlus L)]
    have e : w (cfgMinus L) * decoupledKernel a b L ρ (cfgMinus L) *
        (w ρ * decoupledKernel a b L (cfgPlus L) ρ) =
        w (cfgMinus L) * ((decoupledKernel a b L (cfgPlus L) ρ * decoupledKernel a b L ρ (cfgMinus L)) * w ρ) := by grind
    rw [e, hp]
  unfold crossRatio
  rw [hPP, hMM, hPM, hMP]
  have hwP : w (cfgPlus L) ≠ 0 := ne_of_gt_f (hw (cfgPlus L))
  have hwM : w (cfgMinus L) ≠ 0 := ne_of_gt_f (hw (cfgMinus L))
  have habL : (a * b) ^ L ≠ 0 := ne_of_gt_f (pow_pos_f (OrdField.mul_pos ha hb) L)
  have hZw : cfgSum w ≠ 0 := ne_of_gt_f (cfgSum_pos hw)
  grind

/-- Open-chain nearest-neighbor Ising spatial weight w_gamma^{open}(sigma) = prod_{j=0}^{L-2} (c + s * spin_j * spin_{j+1}). -/
def openChainWeight (c s : F) : {L : Nat} → Cfg L → F
  | 0, _ => 1
  | 1, _ => 1
  | L + 2, σ =>
      openChainWeight c s (fun j : Fin (L + 1) => σ j.castSucc) *
      (if σ (Fin.last L).castSucc == σ (Fin.last (L + 1)) then c + s else c - s)

theorem openChainWeight_pos {c s : F} (hcs : (0 : F) < c - s) (hcp : (0 : F) < c + s) :
    ∀ {L : Nat} (σ : Cfg L), (0 : F) < openChainWeight c s σ
  | 0, _ => OrdField.zero_lt_one
  | 1, _ => OrdField.zero_lt_one
  | L + 2, σ => by
      unfold openChainWeight
      apply OrdField.mul_pos (openChainWeight_pos hcs hcp _)
      cases σ (Fin.last L).castSucc <;> cases σ (Fin.last (L + 1)) <;>
        simp <;> assumption

theorem openChainWeight_flip (c s : F) :
    ∀ {L : Nat} (σ : Cfg L), openChainWeight c s (cfgFlip σ) = openChainWeight c s σ
  | 0, _ => rfl
  | 1, _ => rfl
  | L + 2, σ => by
      unfold openChainWeight
      have ih := openChainWeight_flip c s (fun j : Fin (L + 1) => σ j.castSucc)
      have h1 : (fun j : Fin (L + 1) => cfgFlip σ j.castSucc) = cfgFlip (fun j : Fin (L + 1) => σ j.castSucc) := rfl
      rw [h1, ih]
      unfold cfgFlip
      cases σ (Fin.last L).castSucc <;> cases σ (Fin.last (L + 1)) <;> rfl

theorem openChainWeight_snoc2 (c s : F) {r : Nat} (σ : Cfg r) (b0 b1 : Bool) :
    openChainWeight c s (cfgSnoc (cfgSnoc σ b0) b1) =
      openChainWeight c s (cfgSnoc σ b0) * (if b0 == b1 then c + s else c - s) := by
  change openChainWeight c s (fun j : Fin (r + 1) => cfgSnoc (cfgSnoc σ b0) b1 j.castSucc) *
    (if cfgSnoc (cfgSnoc σ b0) b1 (Fin.last r).castSucc == cfgSnoc (cfgSnoc σ b0) b1 (Fin.last (r + 1)) then c + s else c - s) = _
  have hprefix : (fun j : Fin (r + 1) => cfgSnoc (cfgSnoc σ b0) b1 j.castSucc) = cfgSnoc σ b0 := by
    funext j; exact cfgSnoc_castSucc (cfgSnoc σ b0) b1 j
  have hprev : cfgSnoc (cfgSnoc σ b0) b1 (Fin.last r).castSucc = b0 := by
    rw [cfgSnoc_castSucc, cfgSnoc_last]
  have hlast : cfgSnoc (cfgSnoc σ b0) b1 (Fin.last (r + 1)) = b1 := cfgSnoc_last _ _
  rw [hprefix, hprev, hlast]

/-- Exact 1D transfer recurrence for the open-chain partition function and step-2 numerator! -/
def openHalfSum (a b c s : F) (lastBit : Bool) : (L : Nat) → F
  | 0 => 0
  | k + 1 => cfgSum (fun σ : Cfg k =>
      openChainWeight c s (cfgSnoc σ lastBit) *
      (decoupledKernel a b (k + 1) (cfgPlus (k + 1)) (cfgSnoc σ lastBit)) ^ 2)

theorem openChain_partition_fn (c s : F) (k : Nat) :
    cfgSum (fun σ : Cfg (k + 1) => openChainWeight c s σ) = 2 * (2 * c) ^ k := by
  -- Prove simultaneously that half-sums ending in true and false both equal (2 c)^k
  have hboth : ∀ n : Nat,
      cfgSum (fun σ : Cfg n => openChainWeight c s (cfgSnoc σ true)) = (2 * c) ^ n ∧
      cfgSum (fun σ : Cfg n => openChainWeight c s (cfgSnoc σ false)) = (2 * c) ^ n := by
    intro n; induction n with
    | zero =>
        constructor <;> · simp only [cfgSum, openChainWeight]; grind
    | succ r ihr =>
        obtain ⟨ht, hf⟩ := ihr
        have hstep : ∀ (b1 : Bool),
            cfgSum (fun σ : Cfg (r + 1) => openChainWeight c s (cfgSnoc σ b1)) =
            (if b1 then (c + s) * (2 * c) ^ r + (c - s) * (2 * c) ^ r
             else (c - s) * (2 * c) ^ r + (c + s) * (2 * c) ^ r) := by
          intro b1
          simp only [cfgSum]
          have hT : cfgSum (fun σ : Cfg r => openChainWeight c s (cfgSnoc (cfgSnoc σ true) b1)) =
              (if true == b1 then c + s else c - s) * (2 * c) ^ r := by
            have hrew : (fun σ : Cfg r => openChainWeight c s (cfgSnoc (cfgSnoc σ true) b1)) =
                (fun σ : Cfg r => (if true == b1 then c + s else c - s) * openChainWeight c s (cfgSnoc σ true)) := by
              funext σ; rw [openChainWeight_snoc2]; grind
            rw [hrew, cfgSum_mul_left, ht]
          have hF : cfgSum (fun σ : Cfg r => openChainWeight c s (cfgSnoc (cfgSnoc σ false) b1)) =
              (if false == b1 then c + s else c - s) * (2 * c) ^ r := by
            have hrew : (fun σ : Cfg r => openChainWeight c s (cfgSnoc (cfgSnoc σ false) b1)) =
                (fun σ : Cfg r => (if false == b1 then c + s else c - s) * openChainWeight c s (cfgSnoc σ false)) := by
              funext σ; rw [openChainWeight_snoc2]; grind
            rw [hrew, cfgSum_mul_left, hf]
          rw [hT, hF]; cases b1 <;> simp
        constructor
        · rw [hstep true]; simp only [↓reduceIte]
          have e : (2 * c) ^ (r + 1) = (2 * c) ^ r * (2 * c) := Lean.Grind.Semiring.pow_succ (2 * c) r
          rw [e]; grind
        · rw [hstep false]; simp only [Bool.false_eq_true, ↓reduceIte]
          have e : (2 * c) ^ (r + 1) = (2 * c) ^ r * (2 * c) := Lean.Grind.Semiring.pow_succ (2 * c) r
          rw [e]; grind
  simp only [cfgSum]
  rw [(hboth k).1, (hboth k).2]; grind

/-- Theorem 24 (General-L Open-Chain Ferromagnetic Step-2 Worsening):
    For EVERY L ≥ 2 (L = k + 2), EVERY a > b > 0, and EVERY ferromagnetic coupling c > s > 0,
    squaring the coupled transfer operator breaks single-step blindness IN THE WORSE DIRECTION:
      R_{T^2_{L,open}}(+, -; +, -) > ((a^2 + b^2)/(2 a b))^(2L) = Φ(K_L^2). -/
theorem step2_open_chain_ferro_worsening {a b c s : F}
    (hb : (0 : F) < b) (hab : b < a) (hs : (0 : F) < s) (hcs : s < c) (k : Nat) :
    let L := k + 2
    let w := openChainWeight (L := L) c s
    ((a ^ 2 + b ^ 2) / (2 * a * b)) ^ (2 * L) <
      crossRatio (coupledKernelSq a b L w) (cfgPlus L) (cfgMinus L) (cfgPlus L) (cfgMinus L) := by
  intro L w
  have ha : (0 : F) < a := OrdField.lt_trans hb hab
  have hc : (0 : F) < c := OrdField.lt_trans hs hcs
  have hcm : (0 : F) < c - s := sub_pos_of_lt_f hcs
  have hcp : (0 : F) < c + s := add_pos_f hc hs
  rw [step2_antipodal_expectation_identity ha hb L w (openChainWeight_pos hcm hcp) (openChainWeight_flip c s)]
  -- Step 1: Exact 1D transfer recurrence for S_+(n) = openHalfSum true (n+1) and S_-(n) = openHalfSum false (n+1)
  have hrec : ∀ n : Nat,
      openHalfSum a b c s true (n + 2) = a ^ 2 * ((c + s) * openHalfSum a b c s true (n + 1) + (c - s) * openHalfSum a b c s false (n + 1)) ∧
      openHalfSum a b c s false (n + 2) = b ^ 2 * ((c - s) * openHalfSum a b c s true (n + 1) + (c + s) * openHalfSum a b c s false (n + 1)) := by
    intro n
    have hplus : cfgPlus (n + 2) = cfgSnoc (cfgPlus (n + 1)) true := by
      funext i; refine Fin.lastCases ?_ ?_ i
      · simp [cfgPlus, cfgSnoc_last]
      · intro j; simp [cfgPlus, cfgSnoc_castSucc]
    have hstep : ∀ b1 : Bool,
        openHalfSum a b c s b1 (n + 2) =
        (bondKernel a b true b1) ^ 2 *
          ((if true == b1 then c + s else c - s) * openHalfSum a b c s true (n + 1) +
           (if false == b1 then c + s else c - s) * openHalfSum a b c s false (n + 1)) := by
      intro b1
      unfold openHalfSum
      simp only [cfgSum]
      have hT : cfgSum (fun σ : Cfg n =>
          openChainWeight c s (cfgSnoc (cfgSnoc σ true) b1) *
          decoupledKernel a b (n + 2) (cfgPlus (n + 2)) (cfgSnoc (cfgSnoc σ true) b1) ^ 2) =
          (bondKernel a b true b1) ^ 2 * ((if true == b1 then c + s else c - s) *
          cfgSum (fun σ : Cfg n => openChainWeight c s (cfgSnoc σ true) *
            decoupledKernel a b (n + 1) (cfgPlus (n + 1)) (cfgSnoc σ true) ^ 2)) := by
        rw [← cfgSum_mul_left, ← cfgSum_mul_left]
        apply cfgSum_congr; intro σ
        rw [hplus, decoupledKernel_snoc, openChainWeight_snoc2]; grind
      have hF : cfgSum (fun σ : Cfg n =>
          openChainWeight c s (cfgSnoc (cfgSnoc σ false) b1) *
          decoupledKernel a b (n + 2) (cfgPlus (n + 2)) (cfgSnoc (cfgSnoc σ false) b1) ^ 2) =
          (bondKernel a b true b1) ^ 2 * ((if false == b1 then c + s else c - s) *
          cfgSum (fun σ : Cfg n => openChainWeight c s (cfgSnoc σ false) *
            decoupledKernel a b (n + 1) (cfgPlus (n + 1)) (cfgSnoc σ false) ^ 2)) := by
        rw [← cfgSum_mul_left, ← cfgSum_mul_left]
        apply cfgSum_congr; intro σ
        rw [hplus, decoupledKernel_snoc, openChainWeight_snoc2]; grind
      rw [hT, hF]; grind
    constructor
    · rw [hstep true]; simp [bondKernel]
    · rw [hstep false]; simp [bondKernel]
  -- Step 2: By induction on n, S_+(n+1) - S_-(n+1) > 0, and S_+(n+2) + S_-(n+2) > c^(n+1) * (a^2 + b^2)^(n+2)
  have ha2_gt_b2 : b ^ 2 < a ^ 2 := pow_mono_lt_f hb hab 2 (by omega)
  have hdiff_pos : (0 : F) < a ^ 2 - b ^ 2 := sub_pos_of_lt_f ha2_gt_b2
  have hsum_pos : (0 : F) < a ^ 2 + b ^ 2 := add_pos_f (pow_pos_f ha 2) (pow_pos_f hb 2)
  have hbase : openHalfSum a b c s true 1 = a ^ 2 ∧ openHalfSum a b c s false 1 = b ^ 2 := by
    constructor <;>
    · unfold openHalfSum; simp only [cfgSum, openChainWeight, decoupledKernel, tensorKernel, finProd, cfgPlus, cfgSnoc_last, bondKernel]
      simp; grind
  have hind : ∀ n : Nat,
      (0 : F) < openHalfSum a b c s true (n + 1) - openHalfSum a b c s false (n + 1) ∧
      c ^ n * (a ^ 2 + b ^ 2) ^ (n + 1) ≤ openHalfSum a b c s true (n + 1) + openHalfSum a b c s false (n + 1) := by
    intro n; induction n with
    | zero =>
        rw [hbase.1, hbase.2]
        refine ⟨hdiff_pos, ?_⟩
        have e : c ^ 0 * (a ^ 2 + b ^ 2) ^ 1 = a ^ 2 + b ^ 2 := by grind
        rw [e]; exact le_refl_f _
    | succ r ihr =>
        obtain ⟨hd, hs_le⟩ := ihr
        obtain ⟨ht, hf⟩ := hrec r
        have hpos_sum : (0 : F) < openHalfSum a b c s true (r + 1) + openHalfSum a b c s false (r + 1) :=
          lt_of_lt_of_le_f (OrdField.mul_pos (pow_pos_f hc r) (pow_pos_f hsum_pos (r + 1))) hs_le
        have hD_eq : openHalfSum a b c s true (r + 2) - openHalfSum a b c s false (r + 2) =
            c * (a ^ 2 - b ^ 2) * (openHalfSum a b c s true (r + 1) + openHalfSum a b c s false (r + 1)) +
            s * (a ^ 2 + b ^ 2) * (openHalfSum a b c s true (r + 1) - openHalfSum a b c s false (r + 1)) := by
          rw [ht, hf]; grind
        have hS_eq : openHalfSum a b c s true (r + 2) + openHalfSum a b c s false (r + 2) =
            c * (a ^ 2 + b ^ 2) * (openHalfSum a b c s true (r + 1) + openHalfSum a b c s false (r + 1)) +
            s * (a ^ 2 - b ^ 2) * (openHalfSum a b c s true (r + 1) - openHalfSum a b c s false (r + 1)) := by
          rw [ht, hf]; grind
        refine ⟨?_, ?_⟩
        · rw [hD_eq]
          exact add_pos_f
            (OrdField.mul_pos (OrdField.mul_pos hc hdiff_pos) hpos_sum)
            (OrdField.mul_pos (OrdField.mul_pos hs hsum_pos) hd)
        · rw [hS_eq]
          have h1 := mul_le_mul_of_nonneg_left_f hs_le (le_of_lt_f (OrdField.mul_pos hc hsum_pos))
          have h2 : (0 : F) ≤ s * (a ^ 2 - b ^ 2) * (openHalfSum a b c s true (r + 1) - openHalfSum a b c s false (r + 1)) :=
            le_of_lt_f (OrdField.mul_pos (OrdField.mul_pos hs hdiff_pos) hd)
          have h3 : c ^ (r + 1) * (a ^ 2 + b ^ 2) ^ (r + 2) =
              c * (a ^ 2 + b ^ 2) * (c ^ r * (a ^ 2 + b ^ 2) ^ (r + 1)) := by
            have e1 : c ^ (r + 1) = c ^ r * c := Lean.Grind.Semiring.pow_succ c r
            have e2 : (a ^ 2 + b ^ 2) ^ (r + 2) = (a ^ 2 + b ^ 2) ^ (r + 1) * (a ^ 2 + b ^ 2) := Lean.Grind.Semiring.pow_succ (a ^ 2 + b ^ 2) (r + 1)
            rw [e1, e2]; grind
          rw [h3]
          have hadd := add_le_add_f h1 h2
          have e0 : c * (a ^ 2 + b ^ 2) * (c ^ r * (a ^ 2 + b ^ 2) ^ (r + 1)) + 0 =
              c * (a ^ 2 + b ^ 2) * (c ^ r * (a ^ 2 + b ^ 2) ^ (r + 1)) := by grind
          rw [e0] at hadd; exact hadd
  -- Step 3: Strict inequality at L = k + 2 because the s * (a^2 - b^2) * (S_+ - S_-) term is strictly positive!
  obtain ⟨hd_k, hs_k⟩ := hind k
  obtain ⟨ht_k, hf_k⟩ := hrec k
  have hS_strict : c ^ (k + 1) * (a ^ 2 + b ^ 2) ^ (k + 2) <
      openHalfSum a b c s true (k + 2) + openHalfSum a b c s false (k + 2) := by
    have hS_eq : openHalfSum a b c s true (k + 2) + openHalfSum a b c s false (k + 2) =
        c * (a ^ 2 + b ^ 2) * (openHalfSum a b c s true (k + 1) + openHalfSum a b c s false (k + 1)) +
        s * (a ^ 2 - b ^ 2) * (openHalfSum a b c s true (k + 1) - openHalfSum a b c s false (k + 1)) := by
      rw [ht_k, hf_k]; grind
    rw [hS_eq]
    have h1 := mul_le_mul_of_nonneg_left_f hs_k (le_of_lt_f (OrdField.mul_pos hc hsum_pos))
    have h2 : (0 : F) < s * (a ^ 2 - b ^ 2) * (openHalfSum a b c s true (k + 1) - openHalfSum a b c s false (k + 1)) :=
      OrdField.mul_pos (OrdField.mul_pos hs hdiff_pos) hd_k
    have h3 : c ^ (k + 1) * (a ^ 2 + b ^ 2) ^ (k + 2) =
        c * (a ^ 2 + b ^ 2) * (c ^ k * (a ^ 2 + b ^ 2) ^ (k + 1)) := by
      have e1 : c ^ (k + 1) = c ^ k * c := Lean.Grind.Semiring.pow_succ c k
      have e2 : (a ^ 2 + b ^ 2) ^ (k + 2) = (a ^ 2 + b ^ 2) ^ (k + 1) * (a ^ 2 + b ^ 2) := Lean.Grind.Semiring.pow_succ (a ^ 2 + b ^ 2) (k + 1)
      rw [e1, e2]; grind
    rw [h3]
    have hlt := add_lt_add_right_f h2 (c * (a ^ 2 + b ^ 2) * (c ^ k * (a ^ 2 + b ^ 2) ^ (k + 1)))
    have e0 : 0 + c * (a ^ 2 + b ^ 2) * (c ^ k * (a ^ 2 + b ^ 2) ^ (k + 1)) =
        c * (a ^ 2 + b ^ 2) * (c ^ k * (a ^ 2 + b ^ 2) ^ (k + 1)) := by grind
    rw [e0] at hlt
    have hlt2 := lt_of_lt_of_le_f hlt (add_le_add_left_f h1 _)
    have ecomm : s * (a ^ 2 - b ^ 2) * (openHalfSum a b c s true (k + 1) - openHalfSum a b c s false (k + 1)) +
        c * (a ^ 2 + b ^ 2) * (openHalfSum a b c s true (k + 1) + openHalfSum a b c s false (k + 1)) =
        c * (a ^ 2 + b ^ 2) * (openHalfSum a b c s true (k + 1) + openHalfSum a b c s false (k + 1)) +
        s * (a ^ 2 - b ^ 2) * (openHalfSum a b c s true (k + 1) - openHalfSum a b c s false (k + 1)) := by grind
    rw [ecomm] at hlt2; exact hlt2
  -- Step 4: Divide by (a*b)^L * Z_w = (a*b)^L * 2 * (2*c)^(k+1) = 2^L * c^(k+1) * (a*b)^L and square!
  have hnum_eq : cfgSum (fun ρ => w ρ * decoupledKernel a b L (cfgPlus L) ρ ^ 2) =
      openHalfSum a b c s true (k + 2) + openHalfSum a b c s false (k + 2) := rfl
  have hZw_eq : cfgSum w = 2 * (2 * c) ^ (k + 1) := openChain_partition_fn c s (k + 1)
  have hden_pos : (0 : F) < (a * b) ^ L * cfgSum w :=
    OrdField.mul_pos (pow_pos_f (OrdField.mul_pos ha hb) L) (cfgSum_pos (openChainWeight_pos hcm hcp))
  have h2ab_pos : (0 : F) < (2 * a * b) ^ L :=
    pow_pos_f (OrdField.mul_pos (OrdField.mul_pos two_pos_f ha) hb) L
  have hbase_lt : ((a ^ 2 + b ^ 2) / (2 * a * b)) ^ L <
      cfgSum (fun ρ => w ρ * decoupledKernel a b L (cfgPlus L) ρ ^ 2) / ((a * b) ^ L * cfgSum w) := by
    rw [hnum_eq, hZw_eq, pow_div_f (ne_of_gt_f (OrdField.mul_pos (OrdField.mul_pos two_pos_f ha) hb)) L]
    rw [div_lt_div_iff_f h2ab_pos (OrdField.mul_pos (pow_pos_f (OrdField.mul_pos ha hb) L)
      (OrdField.mul_pos two_pos_f (pow_pos_f (OrdField.mul_pos two_pos_f hc) (k + 1))))]
    have hden_fac : (a * b) ^ L * (2 * (2 * c) ^ (k + 1)) = (2 * a * b) ^ L * c ^ (k + 1) := by
      rw [pow_mul_f 2 c (k + 1)]
      have e2L : (2 : F) ^ L = (2 : F) ^ (k + 1) * 2 := Lean.Grind.Semiring.pow_succ (2 : F) (k + 1)
      have e2ab_base : 2 * a * b = 2 * (a * b) := by grind
      have e2ab : (2 * a * b) ^ L = (2 : F) ^ L * (a * b) ^ L := by rw [e2ab_base, pow_mul_f]
      rw [e2ab, e2L]; grind
    rw [hden_fac]
    have h1 := mul_lt_mul_of_pos_left_f hS_strict h2ab_pos
    have eL : (2 * a * b) ^ L * (c ^ (k + 1) * (a ^ 2 + b ^ 2) ^ (k + 2)) =
        (a ^ 2 + b ^ 2) ^ L * ((2 * a * b) ^ L * c ^ (k + 1)) := by dsimp [L]; grind
    have eR : (2 * a * b) ^ L * (openHalfSum a b c s true (k + 2) + openHalfSum a b c s false (k + 2)) =
        (openHalfSum a b c s true (k + 2) + openHalfSum a b c s false (k + 2)) * (2 * a * b) ^ L := by grind
    rw [eL, eR] at h1; exact h1
  have hpow2L : ((a ^ 2 + b ^ 2) / (2 * a * b)) ^ (2 * L) = (((a ^ 2 + b ^ 2) / (2 * a * b)) ^ L) ^ 2 := by
    have he : 2 * L = L + L := by omega
    rw [he, pow_add_f]; grind
  rw [hpow2L]
  exact pow_mono_lt_f (pow_pos_f (div_pos_f hsum_pos (OrdField.mul_pos (OrdField.mul_pos two_pos_f ha) hb)) L)
    hbase_lt 2 (by omega)

/-- Theorem 25 (Exact L = 2 Step-2 Cross-Ratio Formula & Ferro/Antiferro Separation):
    At L = 2 with w_gamma(σ) = c + s * s_0(σ) s_1(σ) (c > 0, c^2 - s^2 = 1),
    R_{T^2}(+, -; +, -) = ( (a^2 + b^2)^2 / (4 a^2 b^2) + (s / c) * (a^2 - b^2)^2 / (4 a^2 b^2) )^2,
    which strictly exceeds Φ(K_2^2) when s > 0, equals Φ(K_2^2) when s = 0,
    and is strictly below Φ(K_2^2) when s < 0. -/
theorem step2_L2_exact_formula {a b c s : F} (ha : (0 : F) < a) (hb : (0 : F) < b)
    (hcm : (0 : F) < c - s) (hcp : (0 : F) < c + s) :
    let w := openChainWeight (L := 2) c s
    crossRatio (coupledKernelSq a b 2 w) (cfgPlus 2) (cfgMinus 2) (cfgPlus 2) (cfgMinus 2) =
      ((a ^ 2 + b ^ 2) ^ 2 / (4 * a ^ 2 * b ^ 2) +
       (s / c) * ((a ^ 2 - b ^ 2) ^ 2 / (4 * a ^ 2 * b ^ 2))) ^ 2 := by
  intro w
  have hc_pos : (0 : F) < c := by
    have h := add_pos_f hcm hcp
    have e : (c - s) + (c + s) = 2 * c := by grind
    rw [e] at h
    have := div_pos_f h two_pos_f
    have h2ne : (2 : F) ≠ 0 := ne_of_gt_f two_pos_f
    have e2 : 2 * c / 2 = c := by grind
    rw [e2] at this; exact this
  rw [step2_antipodal_expectation_identity ha hb 2 w (openChainWeight_pos hcm hcp) (openChainWeight_flip c s)]
  congr 1
  -- Evaluate the 4-configuration sums directly
  have hnum : cfgSum (fun ρ : Cfg 2 => w ρ * decoupledKernel a b 2 (cfgPlus 2) ρ ^ 2) =
      (c + s) * (a ^ 4 + b ^ 4) + 2 * (c - s) * (a ^ 2 * b ^ 2) := by
    dsimp [w]
    simp only [cfgSum, openChainWeight, decoupledKernel, tensorKernel, finProd, cfgPlus, bondKernel,
      cfgSnoc, Fin.last, Fin.castSucc]
    simp
    grind
  have hden : cfgSum w = 4 * c := by
    have h := openChain_partition_fn c s 1
    have e : 2 * (2 * c) ^ 1 = 4 * c := by grind
    rw [e] at h; exact h
  rw [hnum, hden]
  have h4ab_pos : (0 : F) < 4 * a ^ 2 * b ^ 2 :=
    OrdField.mul_pos (OrdField.mul_pos four_pos_f (pow_pos_f ha 2)) (pow_pos_f hb 2)
  have hd1 : (a * b) ^ 2 * (4 * c) ≠ 0 :=
    ne_of_gt_f (OrdField.mul_pos (pow_pos_f (OrdField.mul_pos ha hb) 2) (OrdField.mul_pos four_pos_f hc_pos))
  have hd2 : 4 * a ^ 2 * b ^ 2 ≠ 0 := ne_of_gt_f h4ab_pos
  have hc_ne : c ≠ 0 := ne_of_gt_f hc_pos
  have hcombine : (a ^ 2 + b ^ 2) ^ 2 / (4 * a ^ 2 * b ^ 2) +
      s / c * ((a ^ 2 - b ^ 2) ^ 2 / (4 * a ^ 2 * b ^ 2)) =
      (c * (a ^ 2 + b ^ 2) ^ 2 + s * (a ^ 2 - b ^ 2) ^ 2) / (c * (4 * a ^ 2 * b ^ 2)) := by
    have hmul : s / c * ((a ^ 2 - b ^ 2) ^ 2 / (4 * a ^ 2 * b ^ 2)) =
        (s * (a ^ 2 - b ^ 2) ^ 2) / (c * (4 * a ^ 2 * b ^ 2)) := div_mul_div_f hc_ne hd2
    have hfirst : (a ^ 2 + b ^ 2) ^ 2 / (4 * a ^ 2 * b ^ 2) =
        (c * (a ^ 2 + b ^ 2) ^ 2) / (c * (4 * a ^ 2 * b ^ 2)) :=
      (div_eq_div_iff_f hd2 (ne_of_gt_f (OrdField.mul_pos hc_pos h4ab_pos))).mpr (by grind)
    rw [hmul, hfirst]; grind
  rw [hcombine]
  exact (div_eq_div_iff_f hd1 (ne_of_gt_f (OrdField.mul_pos hc_pos h4ab_pos))).mpr (by grind)

/-! ## Part 5: Complete L = 2 Character-Basis Spectral Resolution (4 Eigenpairs, Simplicity, Exact Gap) -/

/-- The 4 configurations of Cfg 2 indexed explicitly as (b0, b1). -/
def mkCfg2 (b0 b1 : Bool) : Cfg 2 :=
  fun i => if i.val == 0 then b0 else b1

/-- Character basis functions on Cfg 2: 1, s0, s1, s0*s1. -/
def chi0 (_ : Cfg 2) : F := 1
def chiS0 (σ : Cfg 2) : F := spin (σ ⟨0, by omega⟩)
def chiS1 (σ : Cfg 2) : F := spin (σ ⟨1, by omega⟩)
def chiTop (σ : Cfg 2) : F := spin (σ ⟨0, by omega⟩) * spin (σ ⟨1, by omega⟩)

/-- Coupled L=2 transfer operator action (T_2 f)(σ) = ∑_τ w_γ(σ) K_2(σ, τ) f(τ)
    where w_γ(σ) = c + s * s0(σ) * s1(σ). -/
def T2Apply (a b c s : F) (f : Cfg 2 → F) (σ : Cfg 2) : F :=
  (c + s * chiTop σ) * cfgSum (fun τ => decoupledKernel a b 2 σ τ * f τ)

/-- Helper: evaluate cfgSum over Cfg 2 explicitly into its 4 terms (TT, FT, TF, FF). -/
theorem cfgSum_two (f : Cfg 2 → F) :
    cfgSum f = f (mkCfg2 true true) + f (mkCfg2 false true) +
               f (mkCfg2 true false) + f (mkCfg2 false false) := by
  simp only [cfgSum]
  have e1 : cfgSnoc (cfgSnoc (fun i : Fin 0 => Fin.elim0 i) true) true = mkCfg2 true true := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have e2 : cfgSnoc (cfgSnoc (fun i : Fin 0 => Fin.elim0 i) false) true = mkCfg2 false true := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have e3 : cfgSnoc (cfgSnoc (fun i : Fin 0 => Fin.elim0 i) true) false = mkCfg2 true false := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have e4 : cfgSnoc (cfgSnoc (fun i : Fin 0 => Fin.elim0 i) false) false = mkCfg2 false false := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [e1, e2, e3, e4]; grind

theorem decoupled2_eval (a b : F) (b0 b1 c0 c1 : Bool) :
    decoupledKernel a b 2 (mkCfg2 b0 b1) (mkCfg2 c0 c1) =
      bondKernel a b b0 c0 * bondKernel a b b1 c1 := by
  unfold decoupledKernel tensorKernel mkCfg2
  simp only [finProd, Fin.last, Fin.castSucc]
  simp; grind

/-- Theorem 26 (L = 2 Even-Sector Action):
    With A = (a+b)^2 and B = (a-b)^2, T_2 maps α·1 + δ·(s0 s1) to
      (c α A + s δ B)·1 + (s α A + c δ B)·(s0 s1). -/
theorem L2_even_sector_action (a b c s α δ : F) (σ : Cfg 2) :
    let A := (a + b) ^ 2
    let B := (a - b) ^ 2
    T2Apply a b c s (fun τ => α * chi0 τ + δ * chiTop τ) σ =
      (c * α * A + s * δ * B) * chi0 σ + (s * α * A + c * δ * B) * chiTop σ := by
  intro A B
  have hσ : σ = mkCfg2 (σ ⟨0, by omega⟩) (σ ⟨1, by omega⟩) := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hσ]
  unfold T2Apply
  rw [cfgSum_two]
  cases σ ⟨0, by omega⟩ <;> cases σ ⟨1, by omega⟩ <;>
  · simp [decoupled2_eval, bondKernel, chi0, chiTop, mkCfg2, spin]
    dsimp [A, B]; grind

/-- Theorem 27 (L = 2 Odd-Sector Exact Eigenpairs):
    With C = a^2 - b^2, s0 + s1 is an eigenvector with eigenvalue C(c + s),
    and s0 - s1 is an eigenvector with eigenvalue C(c - s). -/
theorem L2_odd_sector_eigenpairs (a b c s : F) :
    let C := a ^ 2 - b ^ 2
    (∀ σ, T2Apply a b c s (fun τ => chiS0 τ + chiS1 τ) σ = (C * (c + s)) * (chiS0 σ + chiS1 σ)) ∧
    (∀ σ, T2Apply a b c s (fun τ => chiS0 τ - chiS1 τ) σ = (C * (c - s)) * (chiS0 σ - chiS1 σ)) := by
  intro C
  constructor <;> intro σ <;>
  · have hσ : σ = mkCfg2 (σ ⟨0, by omega⟩) (σ ⟨1, by omega⟩) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [hσ]; unfold T2Apply; rw [cfgSum_two]
    cases σ ⟨0, by omega⟩ <;> cases σ ⟨1, by omega⟩ <;>
    · simp [decoupled2_eval, bondKernel, chiS0, chiS1, chiTop, mkCfg2, spin]
      dsimp [C]; grind

/-- Theorem 28 (L = 2 Strictly Positive Perron Eigenvector & Second Even Eigenpair):
    Given a > b > 0, c > s > 0 with c^2 - s^2 = 1, and discriminant root D > 0 satisfying
    D^2 = (A + B)^2 c^2 - 4 A B, let λ_± = ((A+B)c ± D)/2 and
      v_± = (B s) · 1 + (λ_± - A c) · (s0 s1).
    Then:
      (i)   T_2 v_+ = λ_+ v_+ and T_2 v_- = λ_- v_-,
      (ii)  v_+(σ) > 0 at EVERY configuration σ ∈ Cfg 2 (using A - B = 4 a b!),
      (iii) λ_+ * λ_- = C^2 = μ_+ * μ_-. -/
theorem L2_perron_and_even_eigenpairs {a b c s D : F}
    (hb : (0 : F) < b) (hab : b < a) (hs : (0 : F) < s) (hcs : s < c)
    (hhyp : c ^ 2 - s ^ 2 = 1)
    (hD_pos : (0 : F) < D)
    (hD_sq : D ^ 2 = ((a + b) ^ 2 + (a - b) ^ 2) ^ 2 * c ^ 2 - 4 * (a + b) ^ 2 * (a - b) ^ 2) :
    let A := (a + b) ^ 2
    let B := (a - b) ^ 2
    let C := a ^ 2 - b ^ 2
    let lamP := ((A + B) * c + D) / 2
    let lamM := ((A + B) * c - D) / 2
    let vP : Cfg 2 → F := fun σ => (B * s) * chi0 σ + (lamP - A * c) * chiTop σ
    let vM : Cfg 2 → F := fun σ => (B * s) * chi0 σ + (lamM - A * c) * chiTop σ
    (∀ σ, T2Apply a b c s vP σ = lamP * vP σ) ∧
    (∀ σ, T2Apply a b c s vM σ = lamM * vM σ) ∧
    (∀ σ, (0 : F) < vP σ) ∧
    lamP * lamM = C ^ 2 := by
  intro A B C lamP lamM vP vM
  have ha : (0 : F) < a := OrdField.lt_trans hb hab
  have hc : (0 : F) < c := OrdField.lt_trans hs hcs
  have h2ne : (2 : F) ≠ 0 := ne_of_gt_f two_pos_f
  have h4ne : (4 : F) ≠ 0 := ne_of_gt_f four_pos_f
  have h2lamP : 2 * lamP = (A + B) * c + D := by dsimp [lamP]; grind
  have h2lamM : 2 * lamM = (A + B) * c - D := by dsimp [lamM]; grind
  have hD_sq' : D ^ 2 = (A + B) ^ 2 * c ^ 2 - 4 * A * B := hD_sq
  have hcharP : lamP ^ 2 - (A + B) * c * lamP + A * B = 0 := by
    have h4 : 4 * (lamP ^ 2 - (A + B) * c * lamP + A * B) = 0 := by
      have e : 4 * (lamP ^ 2 - (A + B) * c * lamP + A * B) =
          (2 * lamP) ^ 2 - 2 * (A + B) * c * (2 * lamP) + 4 * A * B := by grind
      rw [e, h2lamP]; grind
    grind
  have hcharM : lamM ^ 2 - (A + B) * c * lamM + A * B = 0 := by
    have h4 : 4 * (lamM ^ 2 - (A + B) * c * lamM + A * B) = 0 := by
      have e : 4 * (lamM ^ 2 - (A + B) * c * lamM + A * B) =
          (2 * lamM) ^ 2 - 2 * (A + B) * c * (2 * lamM) + 4 * A * B := by grind
      rw [e, h2lamM]; grind
    grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    dsimp only [vP]
    rw [L2_even_sector_action]
    have e1 : c * (B * s) * A + s * (lamP - A * c) * B = lamP * (B * s) := by grind
    have e2 : s * (B * s) * A + c * (lamP - A * c) * B = lamP * (lamP - A * c) := by
      -- Since s^2 = c^2 - 1, LHS = (c^2 - 1) AB + c B lamP - c^2 AB = c B lamP - AB = lamP^2 - A c lamP = lamP(lamP - Ac)!
      grind
    rw [e1, e2]; grind
  · intro σ
    dsimp only [vM]
    rw [L2_even_sector_action]
    have e1 : c * (B * s) * A + s * (lamM - A * c) * B = lamM * (B * s) := by grind
    have e2 : s * (B * s) * A + c * (lamM - A * c) * B = lamM * (lamM - A * c) := by grind
    rw [e1, e2]; grind
  · -- Strict positivity of vP at every σ: takes values B*s ± (lamP - A*c), so need |2*(lamP - A*c)| < 2*B*s
    -- i.e. (A - B)*c - 2*B*s < D < (A - B)*c + 2*B*s, where A - B = 4*a*b!
    intro σ
    have hAB : A - B = 4 * a * b := by dsimp [A, B]; grind
    have hBpos : (0 : F) < B := pow_pos_f (sub_pos_of_lt_f hab) 2
    have hgap1 : ((A - B) * c + 2 * B * s) ^ 2 - D ^ 2 = 4 * (A - B) * B * s * (c - s) := by
      rw [hD_sq']
      have : ∀ x y : F, ((x - y) * c + 2 * y * s) ^ 2 - ((x + y) ^ 2 * c ^ 2 - 4 * x * y) =
          4 * (x - y) * y * s * (c - s) := fun x y => by clear hcharP hcharM h2lamP h2lamM hD_sq hD_sq'; grind
      exact this A B
    have hgap2 : D ^ 2 - ((A - B) * c - 2 * B * s) ^ 2 = 4 * (A - B) * B * s * (c + s) := by
      rw [hD_sq']
      have : ∀ x y : F, ((x + y) ^ 2 * c ^ 2 - 4 * x * y) - ((x - y) * c - 2 * y * s) ^ 2 =
          4 * (x - y) * y * s * (c + s) := fun x y => by clear hcharP hcharM h2lamP h2lamM hD_sq hD_sq'; grind
      exact this A B
    have hAB_pos : (0 : F) < A - B := by rw [hAB]; exact OrdField.mul_pos (OrdField.mul_pos four_pos_f ha) hb
    have hD_lt : D < (A - B) * c + 2 * B * s := by
      apply lt_of_sq_lt_sq_f (le_of_lt_f (add_pos_f (OrdField.mul_pos hAB_pos hc)
        (OrdField.mul_pos (OrdField.mul_pos two_pos_f hBpos) hs)))
      apply lt_of_sub_pos_f
      have e : ((A - B) * c + 2 * B * s) * ((A - B) * c + 2 * B * s) - D * D =
          ((A - B) * c + 2 * B * s) ^ 2 - D ^ 2 := by clear hcharP hcharM h2lamP h2lamM hD_sq hD_sq'; grind
      rw [e, hgap1]
      exact OrdField.mul_pos (OrdField.mul_pos (OrdField.mul_pos (OrdField.mul_pos four_pos_f hAB_pos) hBpos) hs)
        (sub_pos_of_lt_f hcs)
    have hD_gt : (A - B) * c - 2 * B * s < D := by
      apply lt_of_sq_lt_sq_f (le_of_lt_f hD_pos)
      apply lt_of_sub_pos_f
      have e : D * D - ((A - B) * c - 2 * B * s) * ((A - B) * c - 2 * B * s) =
          D ^ 2 - ((A - B) * c - 2 * B * s) ^ 2 := by clear hcharP hcharM h2lamP h2lamM hD_sq hD_sq'; grind
      rw [e, hgap2]
      exact OrdField.mul_pos (OrdField.mul_pos (OrdField.mul_pos (OrdField.mul_pos four_pos_f hAB_pos) hBpos) hs)
        (add_pos_f hc hs)
    have hchi : chiTop (F := F) σ = 1 ∨ chiTop (F := F) σ = -1 := by
      unfold chiTop spin
      cases σ ⟨0, by omega⟩ <;> cases σ ⟨1, by omega⟩
      · left; simp; grind
      · right; simp; grind
      · right; simp; grind
      · left; simp; grind
    dsimp [vP, chi0]
    rcases hchi with h1 | h1
    · rw [h1]
      have e : B * s * 1 + (lamP - A * c) * 1 = (D - ((A - B) * c - 2 * B * s)) / 2 := by
        dsimp [lamP]; grind
      rw [e]; exact div_pos_f (sub_pos_of_lt_f hD_gt) two_pos_f
    · rw [h1]
      have e : B * s * 1 + (lamP - A * c) * -1 = (((A - B) * c + 2 * B * s) - D) / 2 := by
        dsimp [lamP]; grind
      rw [e]; exact div_pos_f (sub_pos_of_lt_f hD_lt) two_pos_f
  · have h4 : 4 * (lamP * lamM - C ^ 2) = 0 := by
      have hAB_C : A * B = C ^ 2 := by dsimp [A, B, C]; grind
      have e : 4 * (lamP * lamM - C ^ 2) = (2 * lamP) * (2 * lamM) - 4 * A * B := by rw [← hAB_C]; grind
      rw [e, h2lamP, h2lamM]; grind
    grind

/-- Theorem 29 (Strict Total Ordering of All Four L = 2 Eigenvalues & Sharp Subdominant Bounds):
    For a > b > 0, c > s > 0 (c^2 - s^2 = 1):
      (i)   0 < λ_- < μ_- < μ_+ < λ_+,
      (ii)  (a - b)/(a + b) < μ_+ / λ_+ < (a^2 - b^2)/(a^2 + b^2) = κ(T_2). -/
theorem L2_complete_eigenvalue_ordering_and_gap {a b c s D : F}
    (hb : (0 : F) < b) (hab : b < a) (hs : (0 : F) < s) (hcs : s < c)
    (hhyp : c ^ 2 - s ^ 2 = 1)
    (hD_pos : (0 : F) < D)
    (hD_sq : D ^ 2 = ((a + b) ^ 2 + (a - b) ^ 2) ^ 2 * c ^ 2 - 4 * (a + b) ^ 2 * (a - b) ^ 2) :
    let A := (a + b) ^ 2
    let B := (a - b) ^ 2
    let C := a ^ 2 - b ^ 2
    let lamP := ((A + B) * c + D) / 2
    let lamM := ((A + B) * c - D) / 2
    let muP := C * (c + s)
    let muM := C * (c - s)
    (0 : F) < lamM ∧ lamM < muM ∧ muM < muP ∧ muP < lamP ∧
    (a - b) / (a + b) < muP / lamP ∧
    muP / lamP < (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) := by
  intro A B C lamP lamM muP muM
  have ha : (0 : F) < a := OrdField.lt_trans hb hab
  have hc : (0 : F) < c := OrdField.lt_trans hs hcs
  have hC : (0 : F) < C := sub_pos_of_lt_f (pow_mono_lt_f hb hab 2 (by omega))
  have h2ne : (2 : F) ≠ 0 := ne_of_gt_f two_pos_f
  have hAB_pos : (0 : F) < A + B := add_pos_f (pow_pos_f (add_pos_f ha hb) 2) (pow_pos_f (sub_pos_of_lt_f hab) 2)
  have hlamP_pos : (0 : F) < lamP := div_pos_f (add_pos_f (OrdField.mul_pos hAB_pos hc) hD_pos) two_pos_f
  have hprod : lamP * lamM = C ^ 2 := (L2_perron_and_even_eigenpairs hb hab hs hcs hhyp hD_pos hD_sq).2.2.2
  have hlamM_pos : (0 : F) < lamM := by
    have e : lamM = C ^ 2 / lamP := by have hne : lamP ≠ 0 := ne_of_gt_f hlamP_pos; grind
    rw [e]; exact div_pos_f (pow_pos_f hC 2) hlamP_pos
  have hmuM_lt_muP : muM < muP := by
    dsimp [muM, muP]; apply lt_of_sub_pos_f
    have e : C * (c + s) - C * (c - s) = 2 * C * s := by grind
    rw [e]; exact OrdField.mul_pos (OrdField.mul_pos two_pos_f hC) hs
  have hmuP_lt_lamP : muP < lamP := by
    -- 2 muP < (A+B)c + D <=> 2 C (c+s) - (A+B) c < D
    -- Identity: D^2 - (2 C (c+s) - (A+B) c)^2 = 4 C c (A + B - 2 C) (c + s) = 16 C c b^2 (c + s) > 0!
    have hlt : 2 * muP - (A + B) * c < D := by
      apply lt_of_sq_lt_sq_f (le_of_lt_f hD_pos)
      apply lt_of_sub_pos_f
      have hid : D * D - (2 * muP - (A + B) * c) * (2 * muP - (A + B) * c) =
          16 * C * c * b ^ 2 * (c + s) := by
        have hAB_C : A * B = C ^ 2 := by dsimp [A, B, C]; grind
        have hAB_2C : A + B - 2 * C = 4 * b ^ 2 := by dsimp [A, B, C]; grind
        have hDD : D * D = (A + B) ^ 2 * c ^ 2 - 4 * C ^ 2 := by
          have e1 : D * D = D ^ 2 := by grind
          rw [e1, hD_sq, ← hAB_C]; dsimp [A, B]; grind
        rw [hDD]; dsimp only [muP]
        have hgen : ∀ S C0 b2 : F, S - 2 * C0 = 4 * b2 →
            (S ^ 2 * c ^ 2 - 4 * C0 ^ 2) - (2 * (C0 * (c + s)) - S * c) * (2 * (C0 * (c + s)) - S * c) =
            16 * C0 * c * b2 * (c + s) := fun S C0 b2 hS => by clear hD_sq hprod hDD hAB_C hAB_2C; grind
        exact hgen (A + B) C (b ^ 2) hAB_2C
      rw [hid]
      have h16 : (0 : F) < 16 := by
        have e : (16 : F) = 4 * 4 := by grind
        rw [e]; exact OrdField.mul_pos four_pos_f four_pos_f
      exact OrdField.mul_pos (OrdField.mul_pos (OrdField.mul_pos (OrdField.mul_pos h16 hC) hc) (pow_pos_f hb 2))
        (add_pos_f hc hs)
    apply lt_of_sub_pos_f
    have e : lamP - muP = (D - (2 * muP - (A + B) * c)) / 2 := by dsimp [lamP]; grind
    rw [e]; exact div_pos_f (sub_pos_of_lt_f hlt) two_pos_f
  have hlamM_lt_muM : lamM < muM := by
    -- Directly from lamP * lamM = C^2 = muP * muM and muP < lamP!
    have hmuP_pos : (0 : F) < muP := OrdField.mul_pos hC (add_pos_f hc hs)
    have hmu_prod : muP * muM = C ^ 2 := by dsimp [muP, muM]; grind
    have h1 := mul_lt_mul_of_pos_right_f hmuP_lt_lamP hlamM_pos
    rw [hprod, ← hmu_prod] at h1
    have h2 := mul_lt_mul_of_pos_left_f h1 (inv_pos_f hmuP_pos)
    have hne : muP ≠ 0 := ne_of_gt_f hmuP_pos
    have e1 : muP⁻¹ * (muP * lamM) = lamM := by grind
    have e2 : muP⁻¹ * (muP * muM) = muM := by grind
    rw [e1, e2] at h2; exact h2
  refine ⟨hlamM_pos, hlamM_lt_muM, hmuM_lt_muP, hmuP_lt_lamP, ?_, ?_⟩
  · -- Lower bound: (a-b)/(a+b) < muP / lamP
    -- Equivalent to (a-b) * lamP < (a+b) * muP <=> (a-b)*D < 2*(a+b)*C*(c+s) - (a-b)*(A+B)*c
    -- Notice: 2(a+b)C = 2(a+b)^2(a-b) = 2 A (a-b), so RHS = (a-b) * (2 A (c+s) - (A+B) c) = (a-b) * ((A-B)c + 2 A s)!
    -- Wait: ((A-B)c + 2 A s)^2 - D^2 = 4 A s ((A-B) c + (A-B) s) = 4 A (A-B) s (c + s) > 0!
    rw [div_lt_div_iff_f (add_pos_f ha hb) hlamP_pos]
    have hdiff_ab : (0 : F) < a - b := sub_pos_of_lt_f hab
    have hD_lt_rhs : D < (A - B) * c + 2 * A * s := by
      have hAB_pos' : (0 : F) < A - B := by
        have e : A - B = 4 * a * b := by dsimp [A, B]; grind
        rw [e]; exact OrdField.mul_pos (OrdField.mul_pos four_pos_f ha) hb
      have hA_pos : (0 : F) < A := pow_pos_f (add_pos_f ha hb) 2
      apply lt_of_sq_lt_sq_f (le_of_lt_f (add_pos_f (OrdField.mul_pos hAB_pos' hc)
        (OrdField.mul_pos (OrdField.mul_pos two_pos_f hA_pos) hs)))
      apply lt_of_sub_pos_f
      have hid : ((A - B) * c + 2 * A * s) * ((A - B) * c + 2 * A * s) - D * D =
          4 * A * (A - B) * s * (c + s) := by
        have hDD : D * D = (A + B) ^ 2 * c ^ 2 - 4 * A * B := by
          have e1 : D * D = D ^ 2 := by grind
          rw [e1]; exact hD_sq
        rw [hDD]
        have hgen : ∀ x y : F, ((x - y) * c + 2 * x * s) * ((x - y) * c + 2 * x * s) -
            ((x + y) ^ 2 * c ^ 2 - 4 * x * y) = 4 * x * (x - y) * s * (c + s) := fun x y => by
          clear hD_sq hprod hDD; grind
        exact hgen A B
      rw [hid]
      exact OrdField.mul_pos (OrdField.mul_pos (OrdField.mul_pos (OrdField.mul_pos four_pos_f hA_pos) hAB_pos') hs)
        (add_pos_f hc hs)
    apply lt_of_sub_pos_f
    have e : muP * (a + b) - (a - b) * lamP =
        (a - b) * (((A - B) * c + 2 * A * s) - D) / 2 := by
      dsimp [muP, lamP, A, B, C]; grind
    rw [e]
    exact div_pos_f (OrdField.mul_pos hdiff_ab (sub_pos_of_lt_f hD_lt_rhs)) two_pos_f
  · -- Upper bound: muP / lamP < (a^2 - b^2)/(a^2 + b^2) = 2C/(A+B) = κ(T_2)
    -- Equivalent to (A+B) * C * (c+s) < 2 C * lamP = C * ((A+B) c + D) <=> (A+B) s < D!
    -- Identity: D^2 - ((A+B) s)^2 = (A+B)^2 (c^2 - s^2) - 4 A B = (A+B)^2 - 4 A B = (A - B)^2 > 0!
    have ha2b2 : (0 : F) < a ^ 2 + b ^ 2 := add_pos_f (pow_pos_f ha 2) (pow_pos_f hb 2)
    rw [div_lt_div_iff_f hlamP_pos ha2b2]
    have hABs_lt_D : (A + B) * s < D := by
      apply lt_of_sq_lt_sq_f (le_of_lt_f hD_pos)
      apply lt_of_sub_pos_f
      have hid : D * D - ((A + B) * s) * ((A + B) * s) = (A - B) ^ 2 := by
        have hDD : D * D = (A + B) ^ 2 * c ^ 2 - 4 * A * B := by
          have e1 : D * D = D ^ 2 := by grind
          rw [e1]; exact hD_sq
        rw [hDD]
        have hgen : ∀ x y : F, ((x + y) ^ 2 * c ^ 2 - 4 * x * y) - ((x + y) * s) * ((x + y) * s) =
            (x - y) ^ 2 := fun x y => by clear hD_sq hprod hDD; grind
        exact hgen A B
      rw [hid]
      have hAB_pos' : (0 : F) < A - B := by
        have e : A - B = 4 * a * b := by dsimp [A, B]; grind
        rw [e]; exact OrdField.mul_pos (OrdField.mul_pos four_pos_f ha) hb
      exact pow_pos_f hAB_pos' 2
    apply lt_of_sub_pos_f
    have e : (a ^ 2 - b ^ 2) * lamP - muP * (a ^ 2 + b ^ 2) =
        C * (D - (A + B) * s) / 2 := by
      dsimp [muP, lamP, A, B, C]; grind
    rw [e]
    exact div_pos_f (OrdField.mul_pos hC (sub_pos_of_lt_f hABs_lt_D)) two_pos_f

/-- Theorem 30 (L = 2 Complete 4D Eigenbasis Expansion, Spectral Completeness, Uniqueness, and Algebraic Simplicity):
    Every function f : Cfg 2 → F decomposes uniquely as a linear combination of the four eigenvectors
    {v_+, v_-, s0 + s1, s0 - s1}. Consequently:
      (i)   Every eigenvalue η of T_2 lies in {λ_+, λ_-, μ_+, μ_-},
      (ii)  Geometric simplicity: T_2 f = λ_+ f implies f = c_1 v_+ (uniqueness of positive vacuum up to scale!),
      (iii) Algebraic simplicity: (T_2 - λ_+ I)^2 f = 0 implies (T_2 - λ_+ I) f = 0. -/
theorem L2_basis_completeness_and_simplicity {a b c s D : F}
    (hb : (0 : F) < b) (hab : b < a) (hs : (0 : F) < s) (hcs : s < c)
    (hhyp : c ^ 2 - s ^ 2 = 1)
    (hD_pos : (0 : F) < D)
    (hD_sq : D ^ 2 = ((a + b) ^ 2 + (a - b) ^ 2) ^ 2 * c ^ 2 - 4 * (a + b) ^ 2 * (a - b) ^ 2) :
    let A := (a + b) ^ 2
    let B := (a - b) ^ 2
    let C := a ^ 2 - b ^ 2
    let lamP := ((A + B) * c + D) / 2
    let lamM := ((A + B) * c - D) / 2
    let muP := C * (c + s)
    let muM := C * (c - s)
    let vP : Cfg 2 → F := fun σ => (B * s) * chi0 σ + (lamP - A * c) * chiTop σ
    let vM : Cfg 2 → F := fun σ => (B * s) * chi0 σ + (lamM - A * c) * chiTop σ
    let uP : Cfg 2 → F := fun σ => chiS0 σ + chiS1 σ
    let uM : Cfg 2 → F := fun σ => chiS0 σ - chiS1 σ
    -- (1) Explicit 4D eigenbasis expansion for EVERY f : Cfg 2 → F
    (∀ f : Cfg 2 → F, ∃ c1 c2 c3 c4 : F,
      ∀ σ, f σ = c1 * vP σ + c2 * vM σ + c3 * uP σ + c4 * uM σ) ∧
    -- (2) Complete spectrum exhaustion
    (∀ (f : Cfg 2 → F) (η : F), (∃ σ, f σ ≠ 0) → (∀ σ, T2Apply a b c s f σ = η * f σ) →
      η = lamP ∨ η = lamM ∨ η = muP ∨ η = muM) ∧
    -- (3) Geometric simplicity / uniqueness up to scale of the Perron eigenspace
    (∀ f : Cfg 2 → F, (∀ σ, T2Apply a b c s f σ = lamP * f σ) →
      ∃ c1 : F, ∀ σ, f σ = c1 * vP σ) ∧
    -- (4) Algebraic simplicity: ker (T_2 - λ_+ I)^2 = ker (T_2 - λ_+ I)
    (∀ f : Cfg 2 → F,
      (∀ σ, T2Apply a b c s (fun τ => T2Apply a b c s f τ - lamP * f τ) σ =
        lamP * (T2Apply a b c s f σ - lamP * f σ)) →
      ∀ σ, T2Apply a b c s f σ = lamP * f σ) := by
  intro A B C lamP lamM muP muM vP vM uP uM
  have hB_pos : (0 : F) < B := pow_pos_f (sub_pos_of_lt_f hab) 2
  have hBs_ne : B * s ≠ 0 := ne_of_gt_f (OrdField.mul_pos hB_pos hs)
  have hD_ne : D ≠ 0 := ne_of_gt_f hD_pos
  have h2ne : (2 : F) ≠ 0 := ne_of_gt_f two_pos_f
  have h4ne : (4 : F) ≠ 0 := ne_of_gt_f four_pos_f
  obtain ⟨hvP, hvM, _, _⟩ := L2_perron_and_even_eigenpairs hb hab hs hcs hhyp hD_pos hD_sq
  obtain ⟨huP, huM⟩ := L2_odd_sector_eigenpairs a b c s
  obtain ⟨_, hlm_lt_mm, hmm_lt_mp, hmp_lt_lp, _, _⟩ :=
    L2_complete_eigenvalue_ordering_and_gap hb hab hs hcs hhyp hD_pos hD_sq
  -- Linearity of T2Apply
  have hT_lin : ∀ (c1 c2 c3 c4 : F) (σ : Cfg 2),
      T2Apply a b c s (fun τ => c1 * vP τ + c2 * vM τ + c3 * uP τ + c4 * uM τ) σ =
      c1 * lamP * vP σ + c2 * lamM * vM σ + c3 * muP * uP σ + c4 * muM * uM σ := by
    intro c1 c2 c3 c4 σ
    have hlin : ∀ (α β : F) (g h : Cfg 2 → F),
        T2Apply a b c s (fun τ => α * g τ + β * h τ) σ =
        α * T2Apply a b c s g σ + β * T2Apply a b c s h σ := by
      intro α β g h; unfold T2Apply
      have hsplit : (fun τ => decoupledKernel a b 2 σ τ * (α * g τ + β * h τ)) =
          (fun τ => α * (decoupledKernel a b 2 σ τ * g τ) + β * (decoupledKernel a b 2 σ τ * h τ)) := by
        funext τ; grind
      rw [hsplit, cfgSum_add, cfgSum_mul_left, cfgSum_mul_left]; grind
    have hstep1 := hlin 1 1 (fun τ => c1 * vP τ + c2 * vM τ) (fun τ => c3 * uP τ + c4 * uM τ)
    have hstep2 := hlin c1 c2 vP vM
    have hstep3 := hlin c3 c4 uP uM
    have hrew : (fun τ => c1 * vP τ + c2 * vM τ + c3 * uP τ + c4 * uM τ) =
        (fun τ => 1 * (c1 * vP τ + c2 * vM τ) + 1 * (c3 * uP τ + c4 * uM τ)) := by
      funext τ; grind
    rw [hrew, hstep1, hstep2, hstep3, hvP σ, hvM σ, huP σ, huM σ]; grind
  -- Linear independence of {vP, vM, uP, uM}
  have hlin_ind : ∀ (c1 c2 c3 c4 : F),
      (∀ σ, c1 * vP σ + c2 * vM σ + c3 * uP σ + c4 * uM σ = 0) →
      c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by
    intro c1 c2 c3 c4 h0
    have eTT := h0 (mkCfg2 true true)
    have eFT := h0 (mkCfg2 false true)
    have eTF := h0 (mkCfg2 true false)
    have eFF := h0 (mkCfg2 false false)
    simp only [vP, vM, uP, uM, chi0, chiTop, chiS0, chiS1, mkCfg2, spin] at eTT eFT eTF eFF
    have hlamDiff : lamP - lamM = D := by dsimp [lamP, lamM]; grind
    have hc3 : c3 = 0 := by grind
    have hc4 : c4 = 0 := by grind
    have hc1 : c1 = 0 := by
      have hsum_c : (c1 + c2) * (B * s) = 0 := by grind
      have hdiff_c : c1 * (lamP - A * c) + c2 * (lamM - A * c) = 0 := by grind
      have hc12 : c1 + c2 = 0 := by grind
      have hcd : c1 * D = 0 := by grind
      grind
    have hc2 : c2 = 0 := by grind
    exact ⟨hc1, hc2, hc3, hc4⟩
  -- Explicit basis expansion for any f : Cfg 2 → F
  have hexpand : ∀ f : Cfg 2 → F, ∃ c1 c2 c3 c4 : F,
      ∀ σ, f σ = c1 * vP σ + c2 * vM σ + c3 * uP σ + c4 * uM σ := by
    intro f
    let fTT := f (mkCfg2 true true)
    let fFT := f (mkCfg2 false true)
    let fTF := f (mkCfg2 true false)
    let fFF := f (mkCfg2 false false)
    let α := (fTT + fFT + fTF + fFF) / 4
    let β := (fTT - fFT - fTF + fFF) / 4
    let c3 := (fTT - fFF) / 4
    let c4 := (fTF - fFT) / 4
    -- Solve c1 (Bs) + c2 (Bs) = α and c1 (lamP - Ac) + c2 (lamM - Ac) = β
    -- Since (lamP - Ac) - (lamM - Ac) = D:
    -- c1 = (β - (lamM - Ac) * (α / (Bs))) / D, c2 = α/(Bs) - c1
    let c1 := (β - (lamM - A * c) * (α / (B * s))) / D
    let c2 := α / (B * s) - c1
    refine ⟨c1, c2, c3, c4, ?_⟩
    intro σ
    have hσ : σ = mkCfg2 (σ ⟨0, by omega⟩) (σ ⟨1, by omega⟩) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [hσ]
    have hlamDiff : lamP - lamM = D := by dsimp [lamP, lamM]; grind
    cases σ ⟨0, by omega⟩ <;> cases σ ⟨1, by omega⟩ <;>
    · simp only [vP, vM, uP, uM, chi0, chiTop, chiS0, chiS1, mkCfg2, spin]
      dsimp only [c1, c2, c3, c4, α, β, fTT, fFT, fTF, fFF]
      grind
  have hrearr : ∀ (x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 e : F),
      x1 * y1 * z1 + x2 * y2 * z2 + x3 * y3 * z3 + x4 * y4 * z4 =
      e * (x1 * z1 + x2 * z2 + x3 * z3 + x4 * z4) →
      (x1 * (y1 - e)) * z1 + (x2 * (y2 - e)) * z2 + (x3 * (y3 - e)) * z3 + (x4 * (y4 - e)) * z4 = 0 := by
    intro x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 e h; clear hvP hvM huP huM hT_lin hlin_ind hexpand hD_sq hlm_lt_mm hmm_lt_mp hmp_lt_lp; grind
  refine ⟨hexpand, ?_, ?_, ?_⟩
  · -- (2) Spectrum exhaustion
    intro f η ⟨σ0, hnz⟩ heig
    obtain ⟨c1, c2, c3, c4, hf⟩ := hexpand f
    have hzero : ∀ σ, (c1 * (lamP - η)) * vP σ + (c2 * (lamM - η)) * vM σ +
        (c3 * (muP - η)) * uP σ + (c4 * (muM - η)) * uM σ = 0 := by
      intro σ
      have h1 := heig σ
      have hfun : f = fun τ => c1 * vP τ + c2 * vM τ + c3 * uP τ + c4 * uM τ := funext hf
      rw [hfun, hT_lin] at h1
      exact hrearr c1 c2 c3 c4 lamP lamM muP muM (vP σ) (vM σ) (uP σ) (uM σ) η h1
    obtain ⟨e1, e2, e3, e4⟩ := hlin_ind _ _ _ _ hzero
    by_cases h1 : c1 ≠ 0
    · left; grind
    · by_cases h2 : c2 ≠ 0
      · right; left; grind
      · by_cases h3 : c3 ≠ 0
        · right; right; left; grind
        · by_cases h4 : c4 ≠ 0
          · right; right; right; grind
          · exfalso
            have hc1 : c1 = 0 := Classical.byContradiction (fun h => h1 h)
            have hc2 : c2 = 0 := Classical.byContradiction (fun h => h2 h)
            have hc3 : c3 = 0 := Classical.byContradiction (fun h => h3 h)
            have hc4 : c4 = 0 := Classical.byContradiction (fun h => h4 h)
            have h0 := hf σ0
            rw [hc1, hc2, hc3, hc4] at h0
            exact hnz (by grind)
  · -- (3) Geometric simplicity
    intro f heig
    obtain ⟨c1, c2, c3, c4, hf⟩ := hexpand f
    have hzero : ∀ σ, (0 : F) * vP σ + (c2 * (lamM - lamP)) * vM σ +
        (c3 * (muP - lamP)) * uP σ + (c4 * (muM - lamP)) * uM σ = 0 := by
      intro σ
      have h1 := heig σ
      have hfun : f = fun τ => c1 * vP τ + c2 * vM τ + c3 * uP τ + c4 * uM τ := funext hf
      rw [hfun, hT_lin] at h1
      have h2 := hrearr c1 c2 c3 c4 lamP lamM muP muM (vP σ) (vM σ) (uP σ) (uM σ) lamP h1
      have h0 : c1 * (lamP - lamP) = 0 := by clear hvP hvM huP huM hT_lin hlin_ind hexpand hD_sq; grind
      rw [h0] at h2; exact h2
    obtain ⟨_, e2, e3, e4⟩ := hlin_ind _ _ _ _ hzero
    have hsub_ne : ∀ {x y : F}, x < y → x - y ≠ 0 := fun {x y} h heq =>
      ne_of_lt_f h (by clear hvP hvM huP huM hT_lin hlin_ind hexpand hD_sq; grind)
    have hlm_ne : lamM - lamP ≠ 0 := hsub_ne (OrdField.lt_trans (OrdField.lt_trans hlm_lt_mm hmm_lt_mp) hmp_lt_lp)
    have hmp_ne : muP - lamP ≠ 0 := hsub_ne hmp_lt_lp
    have hmm_ne : muM - lamP ≠ 0 := hsub_ne (OrdField.lt_trans hmm_lt_mp hmp_lt_lp)
    have hc2 : c2 = 0 := by grind
    have hc3 : c3 = 0 := by grind
    have hc4 : c4 = 0 := by grind
    refine ⟨c1, fun σ => ?_⟩
    have h0 := hf σ; rw [hc2, hc3, hc4] at h0; grind
  · -- (4) Algebraic simplicity: (T_2 - lamP I)^2 f = 0 -> (T_2 - lamP I) f = 0
    intro f hsq
    obtain ⟨c1, c2, c3, c4, hf⟩ := hexpand f
    have hfun : f = fun τ => c1 * vP τ + c2 * vM τ + c3 * uP τ + c4 * uM τ := funext hf
    have hsub_lin : ∀ (x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 e : F),
        (x1 * y1 * z1 + x2 * y2 * z2 + x3 * y3 * z3 + x4 * y4 * z4) -
        e * (x1 * z1 + x2 * z2 + x3 * z3 + x4 * z4) =
        (x1 * (y1 - e)) * z1 + (x2 * (y2 - e)) * z2 + (x3 * (y3 - e)) * z3 + (x4 * (y4 - e)) * z4 := by
      intros; clear hvP hvM huP huM hT_lin hlin_ind hexpand hD_sq hlm_lt_mm hmm_lt_mp hmp_lt_lp; grind
    have hTf : (fun τ => T2Apply a b c s f τ - lamP * f τ) =
        fun τ => 0 * vP τ + (c2 * (lamM - lamP)) * vM τ +
                 (c3 * (muP - lamP)) * uP τ + (c4 * (muM - lamP)) * uM τ := by
      funext τ; rw [hfun, hT_lin]
      have h1 := hsub_lin c1 c2 c3 c4 lamP lamM muP muM (vP τ) (vM τ) (uP τ) (uM τ) lamP
      have h0 : c1 * (lamP - lamP) = 0 := by clear hvP hvM huP huM hT_lin hlin_ind hexpand hD_sq; grind
      rw [h0] at h1; exact h1
    have hzero : ∀ σ, (0 : F) * vP σ + (c2 * (lamM - lamP) ^ 2) * vM σ +
        (c3 * (muP - lamP) ^ 2) * uP σ + (c4 * (muM - lamP) ^ 2) * uM σ = 0 := by
      intro σ
      have h1 := hsq σ
      rw [hTf, hT_lin] at h1
      have hTf_σ := congrFun hTf σ
      rw [hTf_σ] at h1
      have h2 := hrearr 0 (c2 * (lamM - lamP)) (c3 * (muP - lamP)) (c4 * (muM - lamP))
        lamP lamM muP muM (vP σ) (vM σ) (uP σ) (uM σ) lamP h1
      have ha0 : (0 : F) * (lamP - lamP) = 0 := by clear hvP hvM huP huM hT_lin hlin_ind hexpand hD_sq; grind
      have ha2 : ∀ u v : F, u * v * v = u * v ^ 2 := fun u v => by clear hvP hvM huP huM hT_lin hlin_ind hexpand hD_sq; grind
      rw [ha0, ha2 c2 (lamM - lamP), ha2 c3 (muP - lamP), ha2 c4 (muM - lamP)] at h2
      exact h2
    obtain ⟨_, e2, e3, e4⟩ := hlin_ind _ _ _ _ hzero
    have hsub_ne : ∀ {x y : F}, x < y → x - y ≠ 0 := fun {x y} h heq =>
      ne_of_lt_f h (by clear hvP hvM huP huM hT_lin hlin_ind hexpand hD_sq; grind)
    have hlm_ne : lamM - lamP ≠ 0 := hsub_ne (OrdField.lt_trans (OrdField.lt_trans hlm_lt_mm hmm_lt_mp) hmp_lt_lp)
    have hmp_ne : muP - lamP ≠ 0 := hsub_ne hmp_lt_lp
    have hmm_ne : muM - lamP ≠ 0 := hsub_ne (OrdField.lt_trans hmm_lt_mp hmp_lt_lp)
    have hmul_sq0 : ∀ u v : F, u * v ^ 2 = 0 → v ≠ 0 → u = 0 := fun u v h hv => by
      clear hvP hvM huP huM hT_lin hlin_ind hexpand hD_sq hrearr hsub_lin hTf hzero; grind
    have hc2 : c2 = 0 := hmul_sq0 c2 (lamM - lamP) e2 hlm_ne
    have hc3 : c3 = 0 := hmul_sq0 c3 (muP - lamP) e3 hmp_ne
    have hc4 : c4 = 0 := hmul_sq0 c4 (muM - lamP) e4 hmm_ne
    intro σ
    rw [hfun, hc2, hc3, hc4, hT_lin]
    have hsimp : ∀ x y z1 z2 z3 z4 : F, x * y * z1 + 0 * z2 + 0 * z3 + 0 * z4 = y * (x * z1 + 0 * z2 + 0 * z3 + 0 * z4) := by intros; clear hvP hvM huP huM hT_lin hlin_ind hexpand hD_sq; grind
    have h01 : (0 : F) * lamM * vM σ = 0 * vM σ := by clear hvP hvM huP huM hT_lin hlin_ind hexpand hD_sq; grind
    have h02 : (0 : F) * muP * uP σ = 0 * uP σ := by clear hvP hvM huP huM hT_lin hlin_ind hexpand hD_sq; grind
    have h03 : (0 : F) * muM * uM σ = 0 * uM σ := by clear hvP hvM huP huM hT_lin hlin_ind hexpand hD_sq; grind
    rw [h01, h02, h03]; exact hsimp c1 lamP (vP σ) (vM σ) (uP σ) (uM σ)

end SpinSlice

end BirkhoffObstruction
