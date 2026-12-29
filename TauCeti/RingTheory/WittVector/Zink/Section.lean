/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.AdicLift
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.HomEquiv
import TauCeti.RingTheory.WittVector.Ideal.ConstantCoeff
import TauCeti.RingTheory.WittVector.Ideal.Mul

/-!
# The canonical section `W(k) → W(R)`

Let `k` be a perfect ring of characteristic `p`, and let `π : R →+* k` be a surjective ring
homomorphism such that `R` is complete for the `ker π`-adic topology; for instance `R` is a complete
local ring with perfect residue field `k`, such as `k` itself, `W(k)`, or a complete Noetherian
local `W(k)`-algebra with residue field `k`. Then the reduction `W(π) : W(R) → W(k)` has exactly
one section which is a ring homomorphism, `TauCeti.WittVector.residueSection hπ : W(k) →+* W(R)`
(`TauCeti.WittVector.map_residueSection`, `TauCeti.WittVector.eq_residueSection`). No ring section
`k → R` is assumed; when `R = W(k)` there is none in characteristic `p`. This section is the
`W(k)`-part of Zink's coefficient ring `W^(R) = W(k) ⊕ W^(ker π)`, the coefficient ring of Dieudonné
displays.

Uniqueness holds in a stronger form: two ring homomorphisms `W(k) →+* W(R)` agree as soon as
`π` of the zeroth coordinates of their values agree, provided `R` is `ker π`-adically Hausdorff
(`TauCeti.WittVector.ringHom_ext_residue`). Consequently the section commutes with the Witt vector
Frobenius (`TauCeti.WittVector.residueSection_frobenius`) and is natural for maps of such rings over
`k` (`TauCeti.WittVector.map_residueSection_of_comp_eq`).

## Construction

Write `𝔪 = ker π`, and let `U_n` be the ideal of Witt vectors whose first `n + 1` coordinates lie
in `𝔪 ^ (n + 1)`, so that `W(R) ⧸ U_n` is `W_(n+1)(R ⧸ 𝔪 ^ (n + 1))`. The kernel of
`x ↦ π(x₀)` on `W(R) ⧸ U_n` is nilpotent. Indeed, modulo `W(𝔪)` this kernel becomes the ideal
`V W(k)`, whose `(n + 2)`-nd power lies in `p ^ (n + 1) W(k) ⊆ V ^ (n + 1) W(k)` because `k` has
characteristic `p` (`TauCeti.WittVector.ker_constantCoeff_pow_succ_le`). So its `(n + 2)`-nd power
consists of Witt vectors whose first `n + 1` coordinates lie in `𝔪`, and the `(n + 1)`-st power of
that ideal lies in `U_n` since `W_(n+1)(𝔪) ^ (n + 1) ⊆ W_(n+1)(𝔪 ^ (n + 1))`
(`TruncatedWittVector.ideal_pow_le`). The universal property of `W(k)` among complete rings
(`TauCeti.WittVector.existsUnique_comp_eq_constantCoeff`) then gives unique compatible ring
homomorphisms `W(k) → W(R) ⧸ U_n` over `k`, and they glue to a ring homomorphism into `W(R)`
because `R` is `𝔪`-adically complete.

## Main definitions

* `TauCeti.WittVector.residueSection hπ`: the unique ring homomorphism `W(k) →+* W(R)` which is a
  section of `W(π)`.

## Main results

* `TauCeti.WittVector.ringHom_ext_residue`: ring homomorphisms `W(k) →+* W(R)` are determined by
  `π` of the zeroth coordinates of their values.
* `TauCeti.WittVector.map_residueSection`: `W(π) ∘ s = id`.
* `TauCeti.WittVector.eq_residueSection`: `s` is the only ring homomorphism with
  `π((s y)₀) = y₀`.
* `TauCeti.WittVector.residueSection_frobenius`: `s ∘ F = F ∘ s`.
* `TauCeti.WittVector.map_residueSection_of_comp_eq`: naturality in `R`.

## References

* T. Zink, *The display of a formal p-divisible group*, Astérisque 278 (2002), §1.
* E. Lau, *Relations between Dieudonné displays and crystalline Dieudonné theory*, Algebra Number
  Theory 8 (2014), §1B.
-/

public section

noncomputable section

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

local notation "𝕎" => _root_.WittVector p

/-! ### The filtration `U_n` -/

section Filtration

variable (p) in
/-- The ideal `U_n` of Witt vectors whose first `n + 1` coordinates lie in `𝔞 ^ (n + 1)`, the kernel
of `W(R) → W_(n+1)(R ⧸ 𝔞 ^ (n + 1))`. -/
private def levelIdeal (𝔞 : Ideal R) (n : ℕ) : Ideal (𝕎 R) :=
  (TruncatedWittVector.ideal p (n + 1) (𝔞 ^ (n + 1))).comap (truncate (n + 1))

variable {𝔞 : Ideal R}

private theorem mem_levelIdeal {n : ℕ} {x : 𝕎 R} :
    x ∈ levelIdeal p 𝔞 n ↔ ∀ i ≤ n, x.coeff i ∈ 𝔞 ^ (n + 1) := by
  simp only [levelIdeal, Ideal.mem_comap, TruncatedWittVector.mem_ideal_iff, coeff_truncate]
  exact ⟨fun h i hi ↦ h ⟨i, Nat.lt_succ_of_le hi⟩, fun h i ↦ h i (Nat.le_of_lt_succ i.isLt)⟩

private theorem sub_mem_levelIdeal {n : ℕ} {x y : 𝕎 R} :
    x - y ∈ levelIdeal p 𝔞 n ↔ ∀ i ≤ n, x.coeff i - y.coeff i ∈ 𝔞 ^ (n + 1) := by
  have := forall_coeff_sub_mem_iff x y (𝔞 ^ (n + 1)) (n + 1)
  simp only [Nat.lt_succ_iff] at this
  rw [mem_levelIdeal, this]

variable (p 𝔞) in
private theorem levelIdeal_succ_le (n : ℕ) : levelIdeal p 𝔞 (n + 1) ≤ levelIdeal p 𝔞 n :=
  fun _ hx ↦ mem_levelIdeal.2 fun i hi ↦
    Ideal.pow_le_pow_right n.succ.le_succ (mem_levelIdeal.1 hx i (hi.trans n.le_succ))

private theorem eq_of_forall_mk_eq [IsHausdorff 𝔞 R] {x y : 𝕎 R}
    (h : ∀ n, Ideal.Quotient.mk (levelIdeal p 𝔞 n) x = Ideal.Quotient.mk _ y) : x = y := by
  ext i
  refine (IsHausdorff.eq_iff_smodEq (I := 𝔞)).2 fun n ↦ ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  exact Ideal.pow_le_pow_right (by omega)
    (sub_mem_levelIdeal.1 (Ideal.Quotient.eq.1 (h (n + i))) i (by omega))

/-- A sequence of Witt vectors which is Cauchy for the filtration `U_n` converges. -/
private theorem exists_forall_sub_mem_levelIdeal [IsPrecomplete 𝔞 R] (z : ℕ → 𝕎 R)
    (hz : ∀ n, z (n + 1) - z n ∈ levelIdeal p 𝔞 n) : ∃ x, ∀ n, x - z n ∈ levelIdeal p 𝔞 n := by
  have hz' {m n : ℕ} (hmn : m ≤ n) : z n - z m ∈ levelIdeal p 𝔞 m := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [← sub_add_sub_cancel]
      exact add_mem (antitone_nat_of_succ_le (levelIdeal_succ_le p 𝔞) hmn (hz n)) ih
  -- The `i`-th coordinates of the `z (n + i)` form an `𝔞`-adic Cauchy sequence.
  have hcauchy (i : ℕ) {m n : ℕ} (hmn : m ≤ n) :
      (z (m + i)).coeff i ≡ (z (n + i)).coeff i [SMOD (𝔞 ^ m • ⊤ : Submodule R R)] := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_mem_iff, neg_sub]
    exact Ideal.pow_le_pow_right (by omega) (sub_mem_levelIdeal.1 (hz' (by omega)) i (by omega))
  choose L hL using fun i ↦ IsPrecomplete.prec inferInstance (hcauchy i)
  refine ⟨WittVector.mk p L, fun n ↦ sub_mem_levelIdeal.2 fun i hi ↦ ?_⟩
  have h₁ := SModEq.sub_mem.1 (hL i (n + 1))
  rw [smul_eq_mul, Ideal.mul_top] at h₁
  rw [coeff_mk, ← sub_add_sub_cancel _ ((z (n + 1 + i)).coeff i)]
  refine add_mem ?_ (sub_mem_levelIdeal.1 (hz' (by omega)) i hi)
  rwa [← neg_mem_iff, neg_sub]

variable {T : Type*} [CommRing T]

private theorem exists_forall_mk_eq [IsPrecomplete 𝔞 R] (f : ∀ n, T →+* 𝕎 R ⧸ levelIdeal p 𝔞 n)
    (hf : ∀ n, (Ideal.Quotient.factor (levelIdeal_succ_le p 𝔞 n)).comp (f (n + 1)) = f n) (t : T) :
    ∃ x : 𝕎 R, ∀ n, Ideal.Quotient.mk _ x = f n t := by
  choose z hz using fun n ↦ Ideal.Quotient.mk_surjective (f n t)
  obtain ⟨x, hx⟩ := exists_forall_sub_mem_levelIdeal z fun n ↦ by
    rw [← Ideal.Quotient.eq, ← Ideal.Quotient.factor_mk (levelIdeal_succ_le p 𝔞 n), hz, hz, ← hf n,
      RingHom.comp_apply]
  exact ⟨x, fun n ↦ by rw [← hz n, Ideal.Quotient.eq]; exact hx n⟩

/-- The ring homomorphism into `W(R)` glued from compatible ring homomorphisms into the quotients
`W(R) ⧸ U_n`. -/
private def glue [IsAdicComplete 𝔞 R] (f : ∀ n, T →+* 𝕎 R ⧸ levelIdeal p 𝔞 n)
    (hf : ∀ n, (Ideal.Quotient.factor (levelIdeal_succ_le p 𝔞 n)).comp (f (n + 1)) = f n) :
    T →+* 𝕎 R where
  toFun t := (exists_forall_mk_eq f hf t).choose
  map_one' := eq_of_forall_mk_eq fun n ↦ by
    rw [(exists_forall_mk_eq f hf 1).choose_spec, map_one, map_one]
  map_mul' a b := eq_of_forall_mk_eq fun n ↦ by
    rw [(exists_forall_mk_eq f hf (a * b)).choose_spec, map_mul, map_mul,
      (exists_forall_mk_eq f hf a).choose_spec, (exists_forall_mk_eq f hf b).choose_spec]
  map_zero' := eq_of_forall_mk_eq fun n ↦ by
    rw [(exists_forall_mk_eq f hf 0).choose_spec, map_zero, map_zero]
  map_add' a b := eq_of_forall_mk_eq fun n ↦ by
    rw [(exists_forall_mk_eq f hf (a + b)).choose_spec, map_add, map_add,
      (exists_forall_mk_eq f hf a).choose_spec, (exists_forall_mk_eq f hf b).choose_spec]

private theorem mk_glue [IsAdicComplete 𝔞 R] (f : ∀ n, T →+* 𝕎 R ⧸ levelIdeal p 𝔞 n)
    (hf : ∀ n, (Ideal.Quotient.factor (levelIdeal_succ_le p 𝔞 n)).comp (f (n + 1)) = f n)
    (n : ℕ) (t : T) :
    Ideal.Quotient.mk _ (glue f hf t) = f n t :=
  (exists_forall_mk_eq f hf t).choose_spec n

end Filtration

/-! ### Lifts to the quotients `W(R) ⧸ U_n` -/

variable {k : Type*} [CommRing k] (π : R →+* k)

section Level

variable (p) in
/-- The residue map `W(R) ⧸ U_n →+* k`, `x ↦ π(x₀)`. -/
private def levelResidue (n : ℕ) : 𝕎 R ⧸ levelIdeal p (RingHom.ker π) n →+* k :=
  Ideal.Quotient.lift _ (π.comp constantCoeff) fun x hx ↦ by
    simpa only [RingHom.comp_apply, constantCoeff_apply, ← RingHom.mem_ker] using
      Ideal.pow_le_self n.succ_ne_zero (mem_levelIdeal.1 hx 0 n.zero_le)

private theorem levelResidue_mk (n : ℕ) (x : 𝕎 R) :
    levelResidue p π n (Ideal.Quotient.mk _ x) = π (x.coeff 0) :=
  Ideal.Quotient.lift_mk _ _ _

variable [CharP k p]

/-- The kernel of `x ↦ π(x₀)` on `W(R)` has its `((n + 2) * (n + 1))`-th power in `U_n`. -/
private theorem ker_pow_le_levelIdeal (n : ℕ) :
    RingHom.ker (π.comp (constantCoeff : 𝕎 R →+* R)) ^ ((n + 2) * (n + 1)) ≤
      levelIdeal p (RingHom.ker π) n := by
  -- Modulo `W(ker π)`, the power `K ^ (n + 2)` lies in `(V W(k)) ^ (n + 2) ⊆ p ^ (n + 1) W(k)`,
  -- whose elements have vanishing first `n + 1` coordinates since `k` has characteristic `p`.
  have h₁ : RingHom.ker (π.comp (constantCoeff : 𝕎 R →+* R)) ^ (n + 2) ≤
      (TruncatedWittVector.ideal p (n + 1) (RingHom.ker π)).comap (truncate (n + 1)) := by
    intro x hx
    have hK : (RingHom.ker (π.comp (constantCoeff : 𝕎 R →+* R))).map (map π) ≤
        RingHom.ker (constantCoeff : 𝕎 k →+* k) :=
      Ideal.map_le_iff_le_comap.2 fun y hy ↦ by
        rw [RingHom.mem_ker, RingHom.comp_apply, constantCoeff_apply] at hy
        rw [Ideal.mem_comap, RingHom.mem_ker, constantCoeff_apply, map_coeff, hy]
    have hx' : map π x ∈ RingHom.ker (constantCoeff : 𝕎 k →+* k) ^ (n + 2) :=
      Ideal.pow_right_mono hK _
        (Ideal.map_pow (map π : 𝕎 R →+* 𝕎 k) _ (n + 2) ▸ Ideal.mem_map_of_mem _ hx)
    obtain ⟨y, hy⟩ :=
      Ideal.mem_span_singleton'.1 (ker_constantCoeff_pow_succ_le (p := p) (n + 1) hx')
    simp only [Ideal.mem_comap, TruncatedWittVector.mem_ideal_iff, coeff_truncate,
      RingHom.mem_ker]
    intro i
    rw [← map_coeff, ← hy, ← iterate_verschiebung_iterate_frobenius,
      iterate_verschiebung_coeff_eq_zero _ i.isLt]
  have h₂ : ((TruncatedWittVector.ideal p (n + 1) (RingHom.ker π)).comap (truncate (n + 1))) ^
      (n + 1) ≤ levelIdeal p (RingHom.ker π) n :=
    (Ideal.le_comap_pow _ _).trans (Ideal.comap_mono (TruncatedWittVector.ideal_pow_le _ _ _))
  rw [pow_mul]
  exact (Ideal.pow_right_mono h₁ _).trans h₂

/-- The kernel of the residue map on `W(R) ⧸ U_n` is nilpotent. -/
private theorem ker_levelResidue_pow (n : ℕ) :
    RingHom.ker (levelResidue p π n) ^ ((n + 2) * (n + 1)) = ⊥ := by
  have hle : RingHom.ker (levelResidue p π n) ≤
      (RingHom.ker (π.comp (constantCoeff : 𝕎 R →+* R))).map (Ideal.Quotient.mk _) := by
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Ideal.mem_map_of_mem _ ?_
    rwa [RingHom.mem_ker, levelResidue_mk] at hx
  refine eq_bot_iff.2 ((Ideal.pow_right_mono hle _).trans ?_)
  rw [← Ideal.map_pow, ← Ideal.map_quotient_self (levelIdeal p (RingHom.ker π) n)]
  exact Ideal.map_mono (ker_pow_le_levelIdeal π n)

private theorem isAdicComplete_levelResidue (n : ℕ) :
    IsAdicComplete (RingHom.ker (levelResidue p π n)) (𝕎 R ⧸ levelIdeal p (RingHom.ker π) n) :=
  isAdicComplete_of_pow_smul_eq_bot (k := (n + 2) * (n + 1)) (by
    rw [smul_eq_mul, Ideal.mul_top, ker_levelResidue_pow])

private theorem natCast_mem_ker_levelResidue (n : ℕ) :
    (p : 𝕎 R ⧸ levelIdeal p (RingHom.ker π) n) ∈ RingHom.ker (levelResidue p π n) := by
  rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]

end Level

/-! ### Uniqueness -/

variable [CharP k p] [PerfectRing k p]

/-- **Ring homomorphisms into `W(R)` are determined modulo `ker π`.** Let `π : R →+* k` be a ring
homomorphism to a perfect ring of characteristic `p`, such that `R` is `ker π`-adically Hausdorff.
Two ring homomorphisms `f g : W(k) →+* W(R)` are equal as soon as `π((f x)₀) = π((g x)₀)` for
every `x`. -/
theorem ringHom_ext_residue [IsHausdorff (RingHom.ker π) R] {f g : 𝕎 k →+* 𝕎 R}
    (h : ∀ x, π ((f x).coeff 0) = π ((g x).coeff 0)) : f = g := by
  refine RingHom.ext fun x ↦ eq_of_forall_mk_eq (𝔞 := RingHom.ker π) fun n ↦ ?_
  have := isAdicComplete_levelResidue π n
  have hfg := eq_of_mk_comp_eq (natCast_mem_ker_levelResidue π n)
    (f := (Ideal.Quotient.mk _).comp f) (g := (Ideal.Quotient.mk _).comp g)
    (RingHom.ext fun y ↦ Ideal.Quotient.eq.2 (by
      rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply, map_sub, levelResidue_mk,
        levelResidue_mk, h, sub_self]))
  exact congr($hfg x)

/-! ### Existence -/

section Existence

variable {π} (hπ : Function.Surjective π)

omit [CharP k p] [PerfectRing k p] in
include hπ in
private theorem levelResidue_surjective (n : ℕ) : Function.Surjective (levelResidue p π n) :=
  fun a ↦ by
    obtain ⟨r, rfl⟩ := hπ a
    exact ⟨Ideal.Quotient.mk _ (teichmuller p r), by rw [levelResidue_mk, teichmuller_coeff_zero]⟩

include hπ in
private theorem existsUnique_levelResidue_comp (n : ℕ) :
    ∃! f : 𝕎 k →+* 𝕎 R ⧸ levelIdeal p (RingHom.ker π) n,
      (levelResidue p π n).comp f = constantCoeff :=
  have := isAdicComplete_levelResidue π n
  existsUnique_comp_eq_constantCoeff (levelResidue_surjective hπ n)

/-- The unique ring homomorphism `W(k) →+* W(R) ⧸ U_n` over `k`. -/
private def levelLift (n : ℕ) : 𝕎 k →+* 𝕎 R ⧸ levelIdeal p (RingHom.ker π) n :=
  (existsUnique_levelResidue_comp hπ n).exists.choose

private theorem levelResidue_comp_levelLift (n : ℕ) :
    (levelResidue p π n).comp (levelLift hπ n) = constantCoeff :=
  (existsUnique_levelResidue_comp hπ n).exists.choose_spec

private theorem factor_comp_levelLift (n : ℕ) :
    (Ideal.Quotient.factor (levelIdeal_succ_le p (RingHom.ker π) n)).comp (levelLift hπ (n + 1)) =
      levelLift hπ n := by
  refine (existsUnique_levelResidue_comp hπ n).unique ?_ (levelResidue_comp_levelLift hπ n)
  have : (levelResidue p π n).comp
      (Ideal.Quotient.factor (levelIdeal_succ_le p (RingHom.ker π) n)) =
      levelResidue p π (n + 1) :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ by
      simp only [RingHom.comp_apply, Ideal.Quotient.factor_mk, levelResidue_mk])
  rw [← RingHom.comp_assoc, this, levelResidue_comp_levelLift]

variable [IsAdicComplete (RingHom.ker π) R]

/-- **The canonical section `W(k) → W(R)`.** For a surjective ring homomorphism `π : R →+* k` onto a
perfect ring of characteristic `p`, with `R` complete for the `ker π`-adic topology, this is the
unique ring homomorphism `s : W(k) →+* W(R)` with `W(π) ∘ s = id` (`map_residueSection`,
`eq_residueSection`). -/
def residueSection : 𝕎 k →+* 𝕎 R :=
  glue (levelLift hπ) (factor_comp_levelLift hπ)

private theorem residue_coeff_zero_residueSection (y : 𝕎 k) :
    π ((residueSection hπ y).coeff 0) = y.coeff 0 := by
  rw [← levelResidue_mk π 0, residueSection, mk_glue, ← RingHom.comp_apply,
    levelResidue_comp_levelLift, constantCoeff_apply]

/-- The canonical section is a section of `W(π)`: `W(π) (s y) = y`. -/
@[simp]
theorem map_residueSection (y : 𝕎 k) : map π (residueSection hπ y) = y := by
  suffices (map π).comp (residueSection hπ) = RingHom.id (𝕎 k) from congr($this y)
  exact ringHom_ext_coeff_zero fun y ↦ by
    rw [RingHom.comp_apply, map_coeff, residue_coeff_zero_residueSection, RingHom.id_apply]

/-- The canonical section is a section of `W(π)`, in bundled form. -/
theorem map_comp_residueSection : (map π).comp (residueSection hπ) = RingHom.id (𝕎 k) :=
  RingHom.ext (map_residueSection hπ)

/-- **Uniqueness of the canonical section.** A ring homomorphism `f : W(k) →+* W(R)` with
`π((f y)₀) = y₀` for every `y`, for instance any section of `W(π)`, is the canonical section. -/
theorem eq_residueSection {f : 𝕎 k →+* 𝕎 R} (hf : ∀ y, π ((f y).coeff 0) = y.coeff 0) :
    f = residueSection hπ :=
  ringHom_ext_residue π fun y ↦ by rw [hf, residue_coeff_zero_residueSection]

/-- The canonical section commutes with the Witt vector Frobenius. -/
theorem residueSection_frobenius (y : 𝕎 k) :
    residueSection hπ (frobenius y) = frobenius (residueSection hπ y) := by
  suffices (residueSection hπ).comp _root_.WittVector.frobenius =
      RingHom.comp _root_.WittVector.frobenius (residueSection hπ) from
    congr($this y)
  refine ringHom_ext_residue π fun y ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, residue_coeff_zero_residueSection, ← map_coeff,
    map_frobenius, map_residueSection]

/-- **Naturality of the canonical section.** If `f : R →+* R'` is compatible with surjections
`π : R →+* k` and `π' : R' →+* k` along which `R` and `R'` are complete, then `W(f)` carries the
canonical section of `R` to that of `R'`. -/
theorem map_residueSection_of_comp_eq {R' : Type*} [CommRing R'] {π' : R' →+* k}
    (hπ' : Function.Surjective π') [IsAdicComplete (RingHom.ker π') R'] {f : R →+* R'}
    (hf : π'.comp f = π) (y : 𝕎 k) :
    map f (residueSection hπ y) = residueSection hπ' y := by
  suffices (map f).comp (residueSection hπ) = residueSection hπ' from congr($this y)
  refine eq_residueSection hπ' fun y ↦ ?_
  rw [RingHom.comp_apply, map_coeff, ← RingHom.comp_apply π', hf,
    residue_coeff_zero_residueSection]

end Existence

end TauCeti.WittVector
