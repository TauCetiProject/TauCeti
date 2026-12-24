/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Ramification.FundamentalInequality
public import TauCeti.RingTheory.Valuation.Ramification.Immediate
public import TauCeti.RingTheory.Valuation.Ramification.Tower
import TauCeti.RingTheory.Valuation.Ramification.ValuationBasis

/-!
# Base change of an extension along an immediate extension

Consider fields `K ⊆ F, L ⊆ M` with valuations `vK`, `vF`, `vL`, `vM`, each extending the
valuations below it, where `F / K` is immediate: `e(F/K) = 1` and the residue field map
`k_K → k_F` is surjective. Suppose `M / F` is finite with `[M : F] ≤ e(L/K) · f(L/K)`, as happens
for the compositum `M = F · L` when `[L : K] = e(L/K) · f(L/K)`. Then everything is forced:
by the tower laws for `e` and `f`, and since `e(F/K) = f(F/K) = 1`,
`e(M/F) · f(M/F) = e(L/K) · f(L/K) · e(M/L) · f(M/L)`, while the fundamental inequality for
`M / F` gives `e(M/F) · f(M/F) ≤ [M : F] ≤ e(L/K) · f(L/K)`. All these indices are positive, so
`e(M/L) = f(M/L) = 1`. Hence

* `M / L` is immediate;
* `[M : F] = e(L/K) · f(L/K)`, and `e(M/F) = e(L/K)`, `f(M/F) = f(L/K)`;
* `e(M/F) · f(M/F) = [M : F]`, so equality holds in the fundamental inequality for `M / F`.

For intermediate fields `F` and `L` of a valued field `Ω / K`, where `L / K` is finite with a
valuation basis, so that `[L : K] = e(L/K) · f(L/K)`, the compositum `M = F(L)` qualifies: a
valuation basis of `L / K` is an `F`-basis of `F(L)`
(`Valuation.ValuationIndependent.exists_basis_adjoin`), so `[F(L) : F] = [L : K]`. Hence
`F(L) / L` is immediate, which in this setting says that every nonzero element of `F(L)` is
approximated by an element of `L` better than to its own size.

## Main results

* `Valuation.HasExtension.ramificationIdx_eq_one_of_finrank_le` and
  `Valuation.HasExtension.surjective_algebraMap_residueField_of_finrank_le`: `M / L` is
  immediate.
* `Valuation.HasExtension.finrank_eq_ramificationIdx_mul_finrank_residueField_of_finrank_le`:
  `[M : F] = e(L/K) · f(L/K)`.
* `Valuation.HasExtension.ramificationIdx_eq_of_finrank_le` and
  `Valuation.HasExtension.finrank_residueField_eq_of_finrank_le`: `e(M/F) = e(L/K)` and
  `f(M/F) = f(L/K)`.
* `Valuation.HasExtension.ramificationIdx_mul_finrank_residueField_eq_finrank_of_finrank_le`:
  `e(M/F) · f(M/F) = [M : F]`.
* `Valuation.ValuationIndependent.exists_map_sub_lt_of_mem_adjoin`: for intermediate fields, the
  compositum `F(L)` of an immediate extension `F` with an extension `L` that has a valuation basis
  is immediate over `L`, stated as approximation by elements of `L`.

## References

* F.-V. Kuhlmann and A. Naseem, *Defects of algebraic function fields, completion defects and
  defect quotients*, EMS Series of Congress Reports (2014), 320–349, arXiv:1304.0198, Lemma 2.11.
* F.-V. Kuhlmann, *A classification of Artin–Schreier defect extensions and characterizations of
  defectless fields*, Illinois J. Math. 54 (2010), 397–448, Lemma 2.5 (numbering of
  arXiv:1003.5639v1).
* F.-V. Kuhlmann and A. Rzepka, *The valuation theory of deeply ramified fields and its connection
  with defect extensions*, Trans. Amer. Math. Soc. 376 (2023), 2693–2738, Lemma 2.4.
-/

public section

open IsLocalRing Module

namespace Valuation.HasExtension

variable {K F L M Γ₀ Γ₁ Γ₂ Γ₃ : Type*} [Field K] [Field F] [Field L] [Field M]
  [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
  [Algebra K L] [Algebra L M] [IsScalarTower K L M]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  [LinearOrderedCommGroupWithZero Γ₂] [LinearOrderedCommGroupWithZero Γ₃]
  {vK : Valuation K Γ₀} {vF : Valuation F Γ₁} (vL : Valuation L Γ₂) (vM : Valuation M Γ₃)
  [vK.HasExtension vF] [vF.HasExtension vM] [vK.HasExtension vL] [vL.HasExtension vM]
  [Module.Finite F M]
  (hF : vF.ramificationIdx K = 1)
  (hFres : Function.Surjective
    (algebraMap (ResidueField vK.valuationSubring) (ResidueField vF.valuationSubring)))
  (hM : finrank F M ≤ vL.ramificationIdx K *
    finrank (ResidueField vK.valuationSubring) (ResidueField vL.valuationSubring))

local notation "K₀" => vK.valuationSubring
local notation "F₀" => vF.valuationSubring
local notation "L₀" => vL.valuationSubring
local notation "M₀" => vM.valuationSubring

include hF hFres hM

/-- The chain of inequalities `e(M/F) · f(M/F) ≤ [M : F] ≤ e(L/K) · f(L/K)` collapses: `M / L`
has `e = f = 1`, and `[M : F] = e(L/K) · f(L/K)`. -/
private theorem ramificationIdx_eq_one_and_finrank_residueField_eq_one_of_finrank_le :
    vM.ramificationIdx L = 1 ∧ finrank (ResidueField L₀) (ResidueField M₀) = 1 ∧
      finrank F M = vL.ramificationIdx K * finrank (ResidueField K₀) (ResidueField L₀) := by
  have := HasExtension.comp vK vF vM
  have hfF : finrank (ResidueField K₀) (ResidueField F₀) = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.2
      ⟨(algebraMap (ResidueField K₀) (ResidueField F₀)).injective, hFres⟩
  -- By the tower laws, `e(M/F) = e(L/K) · e(M/L)` and `f(M/F) = f(L/K) · f(M/L)`.
  have he : vM.ramificationIdx F = vL.ramificationIdx K * vM.ramificationIdx L := by
    rw [← ramificationIdx_tower K vL vM, ramificationIdx_tower K vF vM, hF, one_mul]
  have hf : finrank (ResidueField F₀) (ResidueField M₀) =
      finrank (ResidueField K₀) (ResidueField L₀) *
        finrank (ResidueField L₀) (ResidueField M₀) := by
    rw [← finrank_residueField_tower vK vL vM, finrank_residueField_tower vK vF vM, hfF, one_mul]
  -- The fundamental inequality for `M / F`, with positive factors on the left.
  have hfund := ramificationIdx_mul_finrank_residueField_le_finrank vF vM
  have he0 : 0 < vM.ramificationIdx F := vM.ramificationIdx_pos
  have hf0 : 0 < finrank (ResidueField F₀) (ResidueField M₀) := finrank_pos
  rw [he, hf] at hfund
  rw [he] at he0
  rw [hf] at hf0
  -- Write `e(L/K) = a`, `f(L/K) = b`, `e(M/L) = x`, `f(M/L) = y`: then `a x b y ≤ [M : F] ≤ a b`.
  generalize vL.ramificationIdx K = a at *
  generalize finrank (ResidueField K₀) (ResidueField L₀) = b at *
  generalize vM.ramificationIdx L = x at *
  generalize finrank (ResidueField L₀) (ResidueField M₀) = y at *
  have hab : 0 < a * b :=
    Nat.mul_pos (Nat.pos_of_mul_pos_right he0) (Nat.pos_of_mul_pos_right hf0)
  have hxy : x * y ≤ 1 := Nat.le_of_mul_le_mul_left
    (calc a * b * (x * y) = a * x * (b * y) := by ring
      _ ≤ a * b * 1 := by rw [mul_one]; exact hfund.trans hM) hab
  have hx : x = 1 := le_antisymm ((Nat.le_mul_of_pos_right x (Nat.pos_of_mul_pos_left hf0)).trans
    hxy) (Nat.pos_of_mul_pos_left he0)
  have hy : y = 1 := le_antisymm ((Nat.le_mul_of_pos_left y (Nat.pos_of_mul_pos_left he0)).trans
    hxy) (Nat.pos_of_mul_pos_left hf0)
  subst hx hy
  exact ⟨rfl, rfl, le_antisymm hM (by simpa using hfund)⟩

/-- If `F / K` is immediate and `[M : F] ≤ e(L/K) · f(L/K)`, then `e(M/L) = 1`: the value group
of `M` is that of `L`. -/
theorem ramificationIdx_eq_one_of_finrank_le : vM.ramificationIdx L = 1 :=
  (ramificationIdx_eq_one_and_finrank_residueField_eq_one_of_finrank_le vL vM hF hFres hM).1

/-- If `F / K` is immediate and `[M : F] ≤ e(L/K) · f(L/K)`, then the residue field map
`k_L → k_M` is surjective. Together with `e(M/L) = 1`, `M / L` is immediate. -/
theorem surjective_algebraMap_residueField_of_finrank_le :
    Function.Surjective (algebraMap (ResidueField L₀) (ResidueField M₀)) :=
  (Algebra.finrank_eq_one_iff_bijective_algebraMap.1
    (ramificationIdx_eq_one_and_finrank_residueField_eq_one_of_finrank_le
      vL vM hF hFres hM).2.1).2

include vM in
/-- If `F / K` is immediate and `[M : F] ≤ e(L/K) · f(L/K)`, then `[M : F] = e(L/K) · f(L/K)`. -/
theorem finrank_eq_ramificationIdx_mul_finrank_residueField_of_finrank_le :
    finrank F M = vL.ramificationIdx K * finrank (ResidueField K₀) (ResidueField L₀) :=
  (ramificationIdx_eq_one_and_finrank_residueField_eq_one_of_finrank_le vL vM hF hFres hM).2.2

/-- If `F / K` is immediate and `[M : F] ≤ e(L/K) · f(L/K)`, then `e(M/F) = e(L/K)`. -/
theorem ramificationIdx_eq_of_finrank_le : vM.ramificationIdx F = vL.ramificationIdx K := by
  rw [← mul_one (vL.ramificationIdx K), ← ramificationIdx_eq_one_of_finrank_le vL vM hF hFres hM,
    ← ramificationIdx_tower K vL vM, ramificationIdx_tower K vF vM, hF, one_mul]

/-- If `F / K` is immediate and `[M : F] ≤ e(L/K) · f(L/K)`, then `f(M/F) = f(L/K)`. -/
theorem finrank_residueField_eq_of_finrank_le :
    finrank (ResidueField F₀) (ResidueField M₀) = finrank (ResidueField K₀) (ResidueField L₀) := by
  have := HasExtension.comp vK vF vM
  have hfF : finrank (ResidueField K₀) (ResidueField F₀) = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.2
      ⟨(algebraMap (ResidueField K₀) (ResidueField F₀)).injective, hFres⟩
  rw [← mul_one (finrank (ResidueField K₀) (ResidueField L₀)),
    ← (ramificationIdx_eq_one_and_finrank_residueField_eq_one_of_finrank_le
      vL vM hF hFres hM).2.1, ← finrank_residueField_tower vK vL vM,
    finrank_residueField_tower vK vF vM, hfF, one_mul]

/-- **Equality in the fundamental inequality after an immediate base change**: if `F / K` is
immediate and `[M : F] ≤ e(L/K) · f(L/K)`, then `e(M/F) · f(M/F) = [M : F]`. -/
theorem ramificationIdx_mul_finrank_residueField_eq_finrank_of_finrank_le :
    vM.ramificationIdx F * finrank (ResidueField F₀) (ResidueField M₀) = finrank F M := by
  rw [ramificationIdx_eq_of_finrank_le vL vM hF hFres hM,
    finrank_residueField_eq_of_finrank_le vL vM hF hFres hM,
    finrank_eq_ramificationIdx_mul_finrank_residueField_of_finrank_le vL vM hF hFres hM]

end Valuation.HasExtension

namespace Valuation

variable {K Ω Γ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ]
  {w : Valuation Ω Γ} {F L : IntermediateField K Ω} {ι : Type*}

/-- **The compositum with an immediate extension is immediate over a defectless extension.** Let
`F` and `L` be intermediate fields of `Ω / K` and `w` a valuation on `Ω`. If every nonzero `c ∈ F`
has an `a ∈ K` with `w (c - a) < w c`, as for `F / K` immediate, and `L / K` is finite with a
`K`-basis valuation independent for `w`, so that `[L : K] = e · f`, then the same approximation
holds for the compositum `F(L)` over `L`: every nonzero `c ∈ F(L)` has an `a ∈ L` with
`w (c - a) < w c`. -/
theorem ValuationIndependent.exists_map_sub_lt_of_mem_adjoin [FiniteDimensional K L]
    (b : Module.Basis ι K L) (hb : w.ValuationIndependent K fun i ↦ (b i : Ω))
    (happrox : ∀ c : F, c ≠ 0 → ∃ a : K, w ((c : Ω) - algebraMap K Ω a) < w c)
    {c : Ω} (hc : c ∈ IntermediateField.adjoin F (L : Set Ω)) (hc0 : c ≠ 0) :
    ∃ a ∈ L, w (c - a) < w c := by
  set M := IntermediateField.adjoin F (L : Set Ω)
  obtain ⟨b', -, -⟩ := hb.exists_basis_adjoin b happrox
  have : Finite ι := Module.Finite.finite_basis b
  have : Module.Finite F M := Module.Finite.of_basis b'
  -- View `M = F(L)` as an extension of `L`, and the fields as valued by restricting `w`.
  let : Algebra L M := ((algebraMap L Ω).codRestrict M fun x ↦
    IntermediateField.subset_adjoin F _ x.property).toAlgebra
  -- The inclusion `L → F(L)` is the identity on underlying elements of `Ω`.
  have hLM (x : L) : ((algebraMap L M x : M) : Ω) = x := rfl
  have : IsScalarTower L M Ω := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K L M := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K M Ω := .of_algebraMap_eq fun _ ↦ rfl
  have hvb : (w.comap (algebraMap L Ω)).ValuationIndependent K b :=
    valuationIndependent_iff.2 fun s c ↦ by simpa using hb.map_sum s c
  obtain ⟨hF, hFres⟩ :=
    (HasExtension.ramificationIdx_eq_one_and_surjective_algebraMap_residueField_iff
      (w.comap (algebraMap K Ω)) (vF := w.comap (algebraMap F Ω))).2
      fun c hc ↦ by simpa using happrox c hc
  have hM : finrank F M ≤ (w.comap (algebraMap L Ω)).ramificationIdx K *
      finrank (ResidueField (w.comap (algebraMap K Ω)).valuationSubring)
        (ResidueField (w.comap (algebraMap L Ω)).valuationSubring) := by
    rw [hvb.ramificationIdx_mul_finrank_residueField_eq_finrank (w.comap (algebraMap K Ω)),
      finrank_eq_nat_card_basis b', finrank_eq_nat_card_basis b]
  obtain ⟨a, ha⟩ := HasExtension.exists_map_sub_lt (w.comap (algebraMap L Ω))
    (vF := w.comap (algebraMap M Ω))
    (HasExtension.ramificationIdx_eq_one_of_finrank_le _ _ hF hFres hM)
    (HasExtension.surjective_algebraMap_residueField_of_finrank_le _ _ hF hFres hM)
    (c := ⟨c, hc⟩) fun h ↦ hc0 (congrArg Subtype.val h)
  exact ⟨a, a.property, by simpa [hLM] using ha⟩

end Valuation
