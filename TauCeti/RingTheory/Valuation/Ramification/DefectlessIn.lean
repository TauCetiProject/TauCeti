/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Ramification.Idx
public import TauCeti.RingTheory.Valuation.Ramification.ResidueDegree
public import TauCeti.RingTheory.Valuation.ValuationIndependent
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.Ramification.Prolongations
import TauCeti.RingTheory.Valuation.Ramification.ValuationBasis
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Valuation rings defectless in a finite extension

Let `V` be a valuation subring of a field `K`, of any height, and `L / K` a finite extension. The
fundamental inequality states that `∑ e(W/V) · f(W/V) ≤ [L : K]`, the sum over the prolongations `W`
of `V` to `L` (`ValuationSubring.finsum_ramificationIdx_mul_residueDegree_le_finrank`). When it is
an equality, `V`, or the valued field `(K, V)`, is called *defectless in* `L`. No henselian
hypothesis is made, and `V` may have several prolongations.

When `V` has a unique prolongation `W` to `L`, defectlessness is the equality
`e(W/V) · f(W/V) = [L : K]`, and it holds exactly when `L` has a basis over `K` that is valuation
independent for `W`. In a tower `M / L / K` of finite extensions, `V` is defectless in `M` exactly
when it is defectless in `L` and each of its prolongations to `L` is defectless in `M`.

## Main definitions

* `ValuationSubring.IsDefectlessIn`: `V` is defectless in `L`.

## Main results

* `ValuationSubring.isDefectlessIn_iff_of_forall_eq`,
  `ValuationSubring.isDefectlessIn_iff_exists_basis`: the case of a unique prolongation.
* `ValuationSubring.isDefectlessIn_top`: the trivial valuation ring is defectless in every finite
  extension, separable or not.
* `ValuationSubring.isDefectlessIn_congr`: invariance under isomorphisms over `K`.
* `ValuationSubring.isDefectlessIn_tower_iff`: defectlessness in a tower.

## References

* F.-V. Kuhlmann, *A classification of Artin–Schreier defect extensions and characterizations of
  defectless fields*, Illinois J. Math. 54 (2010), 397–448, (1.2) and Lemma 2.1 (numbering of
  arXiv:1003.5639v1).
* F.-V. Kuhlmann and A. Naseem, *Defects of algebraic function fields, completion defects and
  defect quotients*, EMS Series of Congress Reports (2014), 320–349, arXiv:1304.0198, §2.
-/

public section

open Module

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {V : ValuationSubring K}

/-- A valuation subring `V` of `K` is **defectless in** a finite extension `L` of `K` when equality
holds in the fundamental inequality: `∑ e(W/V) · f(W/V) = [L : K]`, the sum over the prolongations
`W` of `V` to `L`. The definition is meant for finite `L / K`; otherwise `[L : K]`, and possibly the
sum, take the junk value `0`. -/
def IsDefectlessIn (V : ValuationSubring K) (L : Type*) [Field L] [Algebra K L] : Prop :=
  ∑ᶠ W : {W : ValuationSubring L // W.comap (algebraMap K L) = V},
    W.val.valuation.ramificationIdx K * W.val.valuation.residueDegree K = finrank K L

/-- The defining property of `ValuationSubring.IsDefectlessIn`. -/
theorem isDefectlessIn_iff :
    V.IsDefectlessIn L ↔ ∑ᶠ W : {W : ValuationSubring L // W.comap (algebraMap K L) = V},
      W.val.valuation.ramificationIdx K * W.val.valuation.residueDegree K = finrank K L :=
  Iff.rfl

/-- By the fundamental inequality, `V` is defectless in a finite extension `L` as soon as
`[L : K] ≤ ∑ e(W/V) · f(W/V)`. -/
theorem isDefectlessIn_iff_finrank_le [FiniteDimensional K L] :
    V.IsDefectlessIn L ↔
      finrank K L ≤ ∑ᶠ W : {W : ValuationSubring L // W.comap (algebraMap K L) = V},
        W.val.valuation.ramificationIdx K * W.val.valuation.residueDegree K :=
  ⟨fun h ↦ (isDefectlessIn_iff.1 h).ge,
    fun h ↦ (finsum_ramificationIdx_mul_residueDegree_le_finrank V).antisymm h⟩

/-- If `W` is the only prolongation of `V` to `L`, then `V` is defectless in `L` exactly when
`e(W/V) · f(W/V) = [L : K]`. -/
theorem isDefectlessIn_iff_of_forall_eq {W : ValuationSubring L}
    (huniq : ∀ W' : ValuationSubring L, W'.comap (algebraMap K L) = V → W' = W) :
    V.IsDefectlessIn L ↔
      W.valuation.ramificationIdx K * W.valuation.residueDegree K = finrank K L := by
  obtain ⟨W', hW'⟩ := V.exists_comap_eq (algebraMap K L)
  have hW : W.comap (algebraMap K L) = V := huniq W' hW' ▸ hW'
  let _ : Unique {W : ValuationSubring L // W.comap (algebraMap K L) = V} :=
    ⟨⟨⟨W, hW⟩⟩, fun W' ↦ Subtype.ext (huniq _ W'.property)⟩
  rw [isDefectlessIn_iff, finsum_unique]
  rfl

/-- If `W` is the only prolongation of `V` to a finite extension `L`, then `V` is defectless in `L`
exactly when `L` has a basis over `K` that is valuation independent for `W`. -/
theorem isDefectlessIn_iff_exists_basis [FiniteDimensional K L] {W : ValuationSubring L}
    (huniq : ∀ W' : ValuationSubring L, W'.comap (algebraMap K L) = V → W' = W) :
    V.IsDefectlessIn L ↔
      ∃ b : Basis (Fin (finrank K L)) K L, W.valuation.ValuationIndependent K b := by
  rw [isDefectlessIn_iff_of_forall_eq huniq, Valuation.residueDegree_def,
    Valuation.HasExtension.ramificationIdx_mul_finrank_residueField_eq_finrank_iff]

/-- A valuation subring of `K` is defectless in `K`. -/
@[simp]
theorem isDefectlessIn_self : V.IsDefectlessIn K :=
  (isDefectlessIn_iff_of_forall_eq fun W hW ↦ W.comap_id.symm.trans hW).2 (by simp)

/-- **The trivial valuation is defectless** in every finite extension, separable or not. -/
@[simp]
theorem isDefectlessIn_top [FiniteDimensional K L] :
    (⊤ : ValuationSubring K).IsDefectlessIn L := by
  have h1 {x : L} (hx : x ≠ 0) : (⊤ : ValuationSubring L).valuation x = 1 :=
    (valuation_eq_one_iff_mem_and_inv_mem _ hx).2 ⟨mem_top _, mem_top _⟩
  refine (isDefectlessIn_iff_exists_basis (W := ⊤) fun W hW ↦ ?_).2
    ⟨finBasis K L, ?_⟩
  · exact W.eq_top_of_forall_algebraMap_mem (k := K) fun a ↦ mem_comap.1 (hW ▸ mem_top a)
  · rw [Valuation.valuationIndependent_iff_forall_le]
    intro s c i hi
    rcases eq_or_ne (c i) 0 with hc | hc
    · simp [hc]
    have hs : ∑ i ∈ s, c i • finBasis K L i ≠ 0 := fun h ↦
      hc (linearIndependent_iff'.1 (finBasis K L).linearIndependent s c h i hi)
    rw [h1 hs]
    exact (valuation_le_one_iff _ _).2 (mem_top _)

/-- Defectlessness is invariant under isomorphisms of extensions of `K`. -/
theorem isDefectlessIn_congr {L' : Type*} [Field L'] [Algebra K L'] (e : L ≃ₐ[K] L') :
    V.IsDefectlessIn L ↔ V.IsDefectlessIn L' := by
  have hcomap (W : ValuationSubring L') : (W.comap (e : L →+* L')).comap (algebraMap K L) =
      W.comap (algebraMap K L') := by
    rw [comap_comap]
    exact congrArg W.comap e.toAlgHom.comp_algebraMap
  have hval (W : ValuationSubring L') : (W.comap (e : L →+* L')).valuation.IsEquiv
      (W.valuation.comap (e : L →+* L')) :=
    (Valuation.isEquiv_iff_valuationSubring _ _).2 (by
      rw [valuationSubring_valuation, Valuation.valuationSubring_comap, valuationSubring_valuation])
  let E₀ : ValuationSubring L' ≃ ValuationSubring L :=
    { toFun W := W.comap (e : L →+* L')
      invFun W := W.comap (e.symm : L' →+* L)
      left_inv W := by ext; simp
      right_inv W := by ext; simp }
  have hE₀ (W) : E₀ W = W.comap (e : L →+* L') := rfl
  let E : {W : ValuationSubring L' // W.comap (algebraMap K L') = V} ≃
      {W : ValuationSubring L // W.comap (algebraMap K L) = V} :=
    E₀.subtypeEquiv fun W ↦ by rw [hE₀, hcomap]
  have hE (W) : (E W).val = W.val.comap (e : L →+* L') := rfl
  rw [isDefectlessIn_iff, isDefectlessIn_iff, ← e.toLinearEquiv.finrank_eq, ← finsum_comp_equiv E]
  refine Eq.congr_left (finsum_congr fun W ↦ ?_)
  rw [hE, (hval W).ramificationIdx_eq,
    (hval W).residueDegree_eq, Valuation.ramificationIdx_comap_algEquiv,
    Valuation.residueDegree_comap_algEquiv]

/-- **Defectlessness in towers.** For finite extensions `M / L / K`, a valuation subring `V` of `K`
is defectless in `M` exactly when it is defectless in `L` and each of its prolongations to `L` is
defectless in `M`. -/
theorem isDefectlessIn_tower_iff (L : Type*) {M : Type*} [Field L] [Field M] [Algebra K L]
    [Algebra K M] [Algebra L M] [IsScalarTower K L M] [FiniteDimensional K M] :
    V.IsDefectlessIn M ↔ V.IsDefectlessIn L ∧
      ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V → W.IsDefectlessIn M := by
  have : FiniteDimensional K L := .left K L M
  have : FiniteDimensional L M := .right K L M
  have := (finite_setOf_comap_eq V (L := L)).to_subtype
  let _ := Fintype.ofFinite {W : ValuationSubring L // W.comap (algebraMap K L) = V}
  -- `e W` and `S W` are the contributions of `W` over `V` and of the prolongations of `W` to `M`.
  let e (W : {W : ValuationSubring L // W.comap (algebraMap K L) = V}) : ℕ :=
    W.val.valuation.ramificationIdx K * W.val.valuation.residueDegree K
  let S (W : {W : ValuationSubring L // W.comap (algebraMap K L) = V}) : ℕ :=
    ∑ᶠ U : {U : ValuationSubring M // U.comap (algebraMap L M) = W},
      U.val.valuation.ramificationIdx L * U.val.valuation.residueDegree L
  have he (W) : 0 < e W := Nat.mul_pos W.val.valuation.ramificationIdx_pos
    W.val.valuation.residueDegree_pos
  have hS (W) : S W ≤ finrank L M := finsum_ramificationIdx_mul_residueDegree_le_finrank W.val
  have hle : ∑ W, e W ≤ finrank K L := by
    simpa only [finsum_eq_sum_of_fintype] using
      finsum_ramificationIdx_mul_residueDegree_le_finrank (L := L) V
  -- `∑ e W * S W ≤ ∑ e W * [M : L] ≤ [M : K]`; `V` is defectless in `M` when both are equalities.
  have h1 : ∑ W, e W * S W ≤ ∑ W, e W * finrank L M :=
    Finset.sum_le_sum fun W _ ↦ Nat.mul_le_mul_left _ (hS W)
  have h2 : ∑ W, e W * finrank L M ≤ finrank K M := by
    rw [← Finset.sum_mul, ← finrank_mul_finrank K L M]
    exact Nat.mul_le_mul_right _ hle
  have hV : V.IsDefectlessIn L ↔ ∑ W, e W * finrank L M = finrank K M := by
    rw [isDefectlessIn_iff, finsum_eq_sum_of_fintype, ← Finset.sum_mul,
      ← finrank_mul_finrank K L M, Nat.mul_left_inj finrank_pos.ne']
  have hW : (∀ W : ValuationSubring L, W.comap (algebraMap K L) = V → W.IsDefectlessIn M) ↔
      ∑ W, e W * S W = ∑ W, e W * finrank L M := by
    rw [Finset.sum_eq_sum_iff_of_le fun W _ ↦ Nat.mul_le_mul_left _ (hS W)]
    simp only [Finset.mem_univ, forall_const, Nat.mul_right_inj (he _).ne', Subtype.forall, S,
      isDefectlessIn_iff]
  rw [isDefectlessIn_iff, finsum_ramificationIdx_mul_residueDegree_tower V L,
    finsum_eq_sum_of_fintype, hV, hW]
  exact ⟨fun h ↦ ⟨h2.antisymm (h.ge.trans h1), h1.antisymm (h2.trans h.ge)⟩, fun h ↦ h.2.trans h.1⟩

end ValuationSubring
