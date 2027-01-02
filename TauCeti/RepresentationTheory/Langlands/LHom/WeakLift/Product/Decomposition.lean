/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Product.Basic
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Twist
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar

/-!
# Extracting a constituent of a weak lift

Let `ψ` and `φ i` be L-homomorphisms from the L-group of `GL_k` to L-groups of general linear
groups, and suppose that `ψ` has the characteristic polynomials of the direct sum of the twists
`det ^ c i ⊗ φ i`. Let `ρ` be a representation of `GL_k(𝔸ᶠ)` with central character `ω`, and `P` a
weak lift of `ρ` along `ψ`. If `π i` is a weak lift of `ρ` along `φ i` for all `i`, then `P` has at
almost all places the Satake parameters of the isobaric sum of the `π i ⊗ ω ^ c i`. Conversely, if
`P` has the Satake parameters of this isobaric sum and all the `π i` but one are known to be weak
lifts, then so is the last one. This is how functorial lifts are found as constituents of other
ones: the symmetric cube of a representation of `GL₂` in the tensor product with its symmetric
square, and the symmetric fourth power in the exterior square of the symmetric cube.

## Main results

* `TauCeti.Langlands.LHom.isPiWeakLift_blockDiagonal_iff_charpoly`: weak lifts of a family along the
  direct sum in terms of characteristic polynomials.
* `TauCeti.Langlands.LHom.isWeakLift_iff_isPiWeakLift_blockDiagonal`: the criterion above.

## References

* H. H. Kim, F. Shahidi, *Functorial products for GL₂ × GL₃ and the symmetric cube for GL₂*,
  Ann. of Math. 155 (2002).
* H. H. Kim, *Functoriality for the exterior square of GL₄ and the symmetric fourth of GL₂*,
  J. Amer. Math. Soc. 16 (2003).
-/

public section

open CategoryTheory Filter IsDedekindDomain Matrix Representation
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace TauCeti.Langlands.LHom

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {k m : ℕ}
  {U : Type*} [AddCommGroup U] [Module ℂ U]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {V' : Type*} [AddCommGroup V'] [Module ℂ V'] {W : Type*} [Group W] [TopologicalSpace W]
  {Φ : HeightOneSpectrum O → Set W}
  {π : ∀ i, Representation ℂ (GL (Fin (n i)) (FiniteAdeleRing O F)) (V i)}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V'}
  {e : (Σ i, Fin (n i)) ≃ Fin m}

/-- **Weak lifts along the direct sum and characteristic polynomials.** The representation `P` is a
weak lift of the family `π` along the direct sum exactly if at almost all places the `π i` have
Satake parameters `t i` and, where there are Frobenius elements, `P` has a Satake parameter whose
characteristic polynomial is the product of those of the `t i`. -/
theorem isPiWeakLift_blockDiagonal_iff_charpoly :
    (blockDiagonal ℂ W e).IsPiWeakLift Φ π P ↔ ∀ᶠ v in cofinite, ∃ t : ∀ i, GL (Fin (n i)) ℂ,
      (∀ i, (π i).HasSatakeParameterAt v (t i)) ∧ ((Φ v).Nonempty →
        ∃ s, P.HasSatakeParameterAt v s ∧ s.val.charpoly = ∏ i, (t i).val.charpoly) := by
  have h (t : ∀ i, GL (Fin (n i)) ℂ) :
      (e.reindexGL ℂ (blockDiagonal'GL ℂ (fun i ↦ Fin (n i)) t)).val.charpoly =
        ∏ i, (t i).val.charpoly := by
    rw [Equiv.coe_reindexGL, ← reindex_apply, charpoly_reindex, coe_blockDiagonal'GL,
      charpoly_blockDiagonal']
  rw [isPiWeakLift_blockDiagonal_iff]
  refine eventually_congr <| .of_forall fun v ↦ exists_congr fun t ↦ and_congr_right fun ht ↦
    forall_congr' fun ⟨w, _⟩ ↦ ⟨fun hP ↦ ⟨_, hP, h t⟩, fun ⟨s, hs, hst⟩ ↦
      hs.congr_charpoly ?_ (hst.trans (h t).symm)⟩
  simpa using (isAdmissible_blockDiagonal (W := W) e).isSemisimple_piGeneralLinearHom (x := (t, w))
    fun i ↦ (ht i).isSemisimple

variable {ρ : Representation ℂ (GL (Fin k) (FiniteAdeleRing O F)) U}
  {φ : ∀ i, LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ k))
    (1 : W →* Aut (coordinateHopfAlgebra ℂ (n i)))}
  {ψ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ k)) (1 : W →* Aut (coordinateHopfAlgebra ℂ m))}
  {c : ι → ℤ} {ω : (FiniteAdeleRing O F)ˣ →* ℂˣ}

/-- **Extracting a constituent of a weak lift.** Suppose that `ψ(t, w)` has the characteristic
polynomial of the direct sum of the matrices `det t ^ c i • φ i (t, w)`. Let `P` be a weak lift
along `ψ` of a representation `ρ` with central character `ω`, and let `π i` be a weak lift of `ρ`
along `φ i` for all `i ≠ i₀`. If `φ i₀` is admissible, then `π i₀` is a weak lift of `ρ` along
`φ i₀` exactly if `P` has, at almost all places, the Satake parameters of the isobaric sum of the
`π i ⊗ ω ^ c i`. -/
theorem isWeakLift_iff_isPiWeakLift_blockDiagonal {i₀ : ι} (hφ : (φ i₀).IsAdmissible)
    (hψ : ∀ t w, (ψ.generalLinearHom (t, w)).val.charpoly =
      ∏ i, (GeneralLinearGroup.scalar (Fin (n i)) (GeneralLinearGroup.det t ^ c i) *
        (φ i).generalLinearHom (t, w)).val.charpoly)
    (hω : ∀ z x, ρ (GeneralLinearGroup.scalar (Fin k) z) x = (ω z : ℂ) • x)
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty) (hP : ψ.IsWeakLift Φ ρ P)
    (hπ : ∀ i ≠ i₀, (φ i).IsWeakLift Φ ρ (π i)) :
    (φ i₀).IsWeakLift Φ ρ (π i₀) ↔ (blockDiagonal ℂ W e).IsPiWeakLift Φ
      (fun i ↦ charTwist ((ω ^ c i).comp GeneralLinearGroup.det) (π i)) P := by
  -- If `t` is a Satake parameter of `ρ`, then twisting by `ω ^ c i` multiplies by `det t ^ c i`.
  have htwist {v : HeightOneSpectrum O} {t : GL (Fin k) ℂ} (ht : ρ.HasSatakeParameterAt v t) (i : ι)
      (s : GL (Fin (n i)) ℂ) :
      (charTwist ((ω ^ c i).comp GeneralLinearGroup.det) (π i)).HasSatakeParameterAt v
        (GeneralLinearGroup.scalar (Fin (n i)) (GeneralLinearGroup.det t ^ c i) * s) ↔
          (π i).HasSatakeParameterAt v s := by
    simpa using hasSatakeParameterAt_charTwist_iff (π := π i) (t := s)
      ((ht.ofLinearCharacter_centralCharacter hω).ofLinearCharacter_zpow (c i))
  rw [isPiWeakLift_blockDiagonal_iff_charpoly]
  constructor
  · intro h
    have hall (i : ι) : (φ i).IsWeakLift Φ ρ (π i) := by
      obtain rfl | hi := eq_or_ne i i₀
      exacts [h, hπ i hi]
    filter_upwards [isWeakLift_iff.1 hP, hΦ,
      eventually_all.2 fun i ↦ (isWeakLift_iff_forall.1 (hall i)).2] with v ⟨t, ht, hP⟩ ⟨w, hw⟩ hall
    exact ⟨_, fun i ↦ (htwist ht i _).2 (hall i t ht w hw), fun _ ↦ ⟨_, hP w hw, hψ t w⟩⟩
  · intro h
    rw [isWeakLift_iff]
    filter_upwards [isWeakLift_iff.1 hP, h, eventually_all.2 fun i ↦ eventually_all.2 fun hi ↦
      (isWeakLift_iff_forall.1 (hπ i hi)).2] with v ⟨t, ht, hP⟩ ⟨s, hs, h⟩ hπ
    refine ⟨t, ht, fun w hw ↦ (htwist ht i₀ _).1 ((hs i₀).congr_charpoly ?_ ?_)⟩
    · rw [GeneralLinearGroup.coe_scalar_mul, ← toLin'_apply', map_smul]
      exact Module.End.IsSemisimple_smul _ (hφ.isSemisimple_generalLinearHom ht.isSemisimple)
    obtain ⟨r, hr, hrs⟩ := h ⟨w, hw⟩
    have hprod :=
      (charpoly_eq_of_isConj ((Units.coeHom _).map_isConj (hr.isConj (hP w hw)))).trans hrs
    -- Cancel the characteristic polynomials of the other constituents.
    have hne (i : ι) (hi : i ∈ Finset.univ.erase i₀) : (s i).val.charpoly =
        (GeneralLinearGroup.scalar (Fin (n i)) (GeneralLinearGroup.det t ^ c i) *
          (φ i).generalLinearHom (t, w)).val.charpoly :=
      charpoly_eq_of_isConj <| (Units.coeHom _).map_isConj <|
        ((htwist ht i _).2 (hπ i (Finset.ne_of_mem_erase hi) t ht w hw)).isConj (hs i)
    rw [Units.coeHom_apply, hψ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), Finset.prod_congr rfl hne] at hprod
    exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ ↦ (charpoly_monic _).ne_zero)
      hprod).symm

end TauCeti.Langlands.LHom
