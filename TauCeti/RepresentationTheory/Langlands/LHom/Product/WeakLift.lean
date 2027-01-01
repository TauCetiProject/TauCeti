/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.Product.GeneralLinear
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Basic
import TauCeti.Algebra.Group.Conj.Prod

/-!
# Weak lifts from products of general linear groups

Let `F` be the fraction field of a Dedekind domain `O` with finite residue fields, for example a
number field with its ring of integers, and let `𝔸ᶠ` be its ring of finite adeles. Let `β` be an
L-homomorphism from the L-group of `∏ i, GL_{n i}` to the L-group of `GL_m` over `ℂ`, with matrix
part `(t, w) ↦ β(t, w)`. A representation `P` of `GL_m(𝔸ᶠ)` is a *weak lift* of a family of
representations `π i` of `GL_{n i}(𝔸ᶠ)` along `β` if, at almost all places `v`, every `π i` has a
Satake parameter `t i` and `P` has the Satake parameter `β(t, w)` for every Frobenius element `w` at
`v`. This is the analogue of `TauCeti.Langlands.LHom.IsWeakLift` for the group `∏ i, GL_{n i}`.
Informally, the tuple of the `t i` is the Satake parameter at `v` of the external tensor product of
the `π i`, which is not formalized here. The sets `Φ v` of Frobenius elements are parameters, with the conventions explained there. In
particular the definition is meant for sets `Φ v` that are nonempty at almost all places.

If `β` is the direct sum, then `P` has at almost all places the Satake parameters of the isobaric
sum of the `π i`; if `β` is a tensor product `GL_a × GL_b → GL_{ab}`, then `P` is a weak functorial
product `π₁ ⊠ π₂`. Nothing is claimed about the existence of automorphic `P`.

The main theorem compares lifts of one representation with lifts of a family. Let `φ i` be
L-homomorphisms from the L-group of `GL_k` to the L-groups of the `GL_{n i}`, and let `π i` be a
weak lift of `ρ` along `φ i`. Suppose that at almost all places `ρ` has Satake parameters and there
are Frobenius elements. Then `P` is a weak lift of `ρ` along `β ∘ (φ i)ᵢ` exactly if it is a weak
lift of the family `π` along `β`. So a lift along a direct sum `⨁ i, φ i` is found by lifting along
the `φ i` and forming an isobaric sum.

## Main definitions

* `TauCeti.Langlands.LHom.IsPiWeakLift`: weak lifts of a family of representations.

## Main results

* `TauCeti.Langlands.LHom.isWeakLift_comp_pi_iff`, `TauCeti.Langlands.LHom.IsPiWeakLift.comp_pi`:
  the comparison above.
* `TauCeti.Langlands.LHom.IsWeakLift.comp_isPiWeakLift`: a weak lift of a weak lift of a family.
* `TauCeti.Langlands.LHom.IsPiWeakLift.eventually_isConj`: two weak lifts of a family have the same
  Satake parameters up to conjugation at almost all places.
* `TauCeti.Langlands.LHom.isPiWeakLift_smul_iff`, `TauCeti.Langlands.LHom.isPiWeakLift_congr`: weak
  lifts depend only on the class of `β` up to conjugation, and on the representations up to
  isomorphism.
* `TauCeti.Langlands.LHom.isPiWeakLift_blockDiagonal_iff`,
  `TauCeti.Langlands.LHom.isPiWeakLift_kroneckerPi_iff`: weak lifts along direct sums and tensor
  products in terms of Satake parameters.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
* R. P. Langlands, *Problems in the theory of automorphic forms*.
-/

public section

open CategoryTheory Filter IsDedekindDomain Matrix NumberField SemidirectProduct WithConv
open TauCeti.GeneralLinear (coordinateHopfAlgebra)
open _root_.CommHopfAlgCat (piAction)

namespace TauCeti.Langlands.LHom

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] {ι : Type*} {n : ι → ℕ} {k l m : ℕ}
  {U : Type*} [AddCommGroup U] [Module ℂ U]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {V' V'' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V''] [Module ℂ V'']
  {W : Type*} [Group W] [TopologicalSpace W]

section Finite

variable [Finite ι]

/-- **Weak lifts from `∏ i, GL_{n i}`.** The representation `P` of `GL_m(𝔸ᶠ)` is a weak lift of the
family of representations `π i` of `GL_{n i}(𝔸ᶠ)` along `β`, for the sets `Φ v` of Frobenius
elements, if at almost all places `v` there are Satake parameters `t i` of the `π i` such that
`β(t, w)` is a Satake parameter of `P` for all `w ∈ Φ v`. Where `Φ v` is empty this says nothing
about `P`, so `Φ v` should be nonempty at almost all `v`. -/
def IsPiWeakLift
    (β : LHom (piAction.{0, 0} fun i ↦ (1 : W →* Aut (coordinateHopfAlgebra ℂ (n i))))
      (1 : W →* Aut (coordinateHopfAlgebra ℂ m)))
    (Φ : HeightOneSpectrum O → Set W)
    (π : ∀ i, Representation ℂ (GL (Fin (n i)) (FiniteAdeleRing O F)) (V i))
    (P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V') : Prop :=
  ∀ᶠ v in cofinite, ∃ t : ∀ i, GL (Fin (n i)) ℂ, (∀ i, (π i).HasSatakeParameterAt v (t i)) ∧
    ∀ w ∈ Φ v, P.HasSatakeParameterAt v (β.piGeneralLinearHom (t, w))

variable
  {β : LHom (piAction.{0, 0} fun i ↦ (1 : W →* Aut (coordinateHopfAlgebra ℂ (n i))))
    (1 : W →* Aut (coordinateHopfAlgebra ℂ m))}
  {ψ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ m)) (1 : W →* Aut (coordinateHopfAlgebra ℂ l))}
  {Φ Φ' : HeightOneSpectrum O → Set W}
  {π : ∀ i, Representation ℂ (GL (Fin (n i)) (FiniteAdeleRing O F)) (V i)}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V'}

/-- The definition of a weak lift of a family. -/
theorem isPiWeakLift_iff :
    β.IsPiWeakLift Φ π P ↔ ∀ᶠ v in cofinite, ∃ t : ∀ i, GL (Fin (n i)) ℂ,
      (∀ i, (π i).HasSatakeParameterAt v (t i)) ∧
        ∀ w ∈ Φ v, P.HasSatakeParameterAt v (β.piGeneralLinearHom (t, w)) :=
  .rfl

/-- **The choice of the Satake parameters does not matter**: `P` is a weak lift of the family `π`
exactly if every `π i` has Satake parameters at almost all places and, at almost all places, every
family `t` of Satake parameters of the `π i` gives the Satake parameters `β(t, w)` of `P`. -/
theorem isPiWeakLift_iff_forall :
    β.IsPiWeakLift Φ π P ↔ (∀ i, ∀ᶠ v in cofinite, ∃ t, (π i).HasSatakeParameterAt v t) ∧
      ∀ᶠ v in cofinite, ∀ t : ∀ i, GL (Fin (n i)) ℂ, (∀ i, (π i).HasSatakeParameterAt v (t i)) →
        ∀ w ∈ Φ v, P.HasSatakeParameterAt v (β.piGeneralLinearHom (t, w)) := by
  rw [isPiWeakLift_iff, ← eventually_all, ← eventually_and]
  refine eventually_congr (.of_forall fun v ↦
    ⟨fun ⟨t, ht, h⟩ ↦ ⟨fun i ↦ ⟨t i, ht i⟩, fun t' ht' w hw ↦ ?_⟩, fun ⟨ht, h⟩ ↦ ?_⟩)
  · exact (h w hw).congr_isConj <| β.piGeneralLinearHom.toMonoidHom.map_isConj <|
      (Prod.isConj_iff _ _).2 ⟨Pi.isConj_iff.2 fun i ↦ (ht i).isConj (ht' i), .refl w⟩
  · choose t ht using ht
    exact ⟨t, ht, h t ht⟩

/-- If `t v i` is a Satake parameter of `π i` at almost all places `v`, then `P` is a weak lift of
the family exactly if the `β(t v, w)` are Satake parameters of `P` at almost all places. -/
theorem isPiWeakLift_iff_of_eventually {t : HeightOneSpectrum O → ∀ i, GL (Fin (n i)) ℂ}
    (ht : ∀ᶠ v in cofinite, ∀ i, (π i).HasSatakeParameterAt v (t v i)) :
    β.IsPiWeakLift Φ π P ↔ ∀ᶠ v in cofinite, ∀ w ∈ Φ v,
      P.HasSatakeParameterAt v (β.piGeneralLinearHom (t v, w)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [(isPiWeakLift_iff_forall.1 h).2, ht] with v h ht using h _ ht
  · filter_upwards [h, ht] with v h ht using ⟨_, ht, h⟩

/-- **Weak lifts of a family depend only on the conjugacy classes of the Frobenius elements.** -/
theorem IsPiWeakLift.of_isConj (h : β.IsPiWeakLift Φ π P)
    (hΦ : ∀ᶠ v in cofinite, ∀ w' ∈ Φ' v, ∃ w ∈ Φ v, IsConj w w') : β.IsPiWeakLift Φ' π P := by
  filter_upwards [h, hΦ] with v ⟨t, ht, h⟩ hΦ
  refine ⟨t, ht, fun w' hw' ↦ ?_⟩
  obtain ⟨w, hw, hww⟩ := hΦ w' hw'
  exact (h w hw).congr_isConj <| β.piGeneralLinearHom.toMonoidHom.map_isConj <|
    (Prod.isConj_iff _ _).2 ⟨.refl t, hww⟩

/-- A weak lift of a family has Satake parameters at almost all places, if there are Frobenius
elements at almost all places. -/
theorem IsPiWeakLift.eventually_exists_hasSatakeParameterAt (h : β.IsPiWeakLift Φ π P)
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty) :
    ∀ᶠ v in cofinite, ∃ s, P.HasSatakeParameterAt v s := by
  filter_upwards [h, hΦ] with v ⟨t, _, h⟩ ⟨w, hw⟩
  exact ⟨_, h w hw⟩

/-- **Weak lifts of a family are unique at almost all places**, if there are Frobenius elements at
almost all places. -/
theorem IsPiWeakLift.eventually_isConj
    {P' : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V''}
    (h : β.IsPiWeakLift Φ π P) (h' : β.IsPiWeakLift Φ π P')
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty) :
    ∀ᶠ v in cofinite, ∀ s s', P.HasSatakeParameterAt v s → P'.HasSatakeParameterAt v s' →
      IsConj s s' := by
  filter_upwards [h, (isPiWeakLift_iff_forall.1 h').2, hΦ] with v ⟨t, ht, h⟩ h' ⟨w, hw⟩ s s' hs hs'
  exact (hs.isConj (h w hw)).trans ((h' t ht w hw).isConj hs')

/-- **Weak lifts of a family are invariant under isomorphism** of the representations. -/
theorem isPiWeakLift_congr {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    {U' : Type*} [AddCommGroup U'] [Module ℂ U']
    {π' : ∀ i, Representation ℂ (GL (Fin (n i)) (FiniteAdeleRing O F)) (U i)}
    {P' : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) U'}
    (e : ∀ i, (π i).Equiv (π' i)) (e' : P.Equiv P') :
    β.IsPiWeakLift Φ π P ↔ β.IsPiWeakLift Φ π' P' := by
  simp only [isPiWeakLift_iff, (e _).hasSatakeParameterAt_iff, e'.hasSatakeParameterAt_iff]

/-- **Weak lifts of a family depend only on the class of the L-homomorphism** up to conjugation by a
point of `GL_m`. -/
@[simp]
theorem isPiWeakLift_smul_iff
    [SeparatelyContinuousMul (LGroup (1 : W →* Aut (coordinateHopfAlgebra ℂ m)) ℂ)]
    (g : WithConv (coordinateHopfAlgebra ℂ m →ₐ[ℂ] ℂ)) :
    (g • β).IsPiWeakLift Φ π P ↔ β.IsPiWeakLift Φ π P := by
  have hg (x) : IsConj (β.piGeneralLinearHom x) ((g • β).piGeneralLinearHom x) :=
    isConj_iff.2 ⟨_, (β.piGeneralLinearHom_smul_apply g x).symm⟩
  exact eventually_congr <| .of_forall fun v ↦ exists_congr fun t ↦ and_congr_right fun _ ↦
    forall₂_congr fun w _ ↦ ⟨fun h ↦ h.congr_isConj (hg _).symm, fun h ↦ h.congr_isConj (hg _)⟩

/-- A weak lift along `ψ` of a weak lift of a family along `β` is a weak lift of the family along
`ψ ∘ β`. -/
theorem IsWeakLift.comp_isPiWeakLift {Q : Representation ℂ (GL (Fin l) (FiniteAdeleRing O F)) V''}
    (hψ : ψ.IsWeakLift Φ P Q) (hβ : β.IsPiWeakLift Φ π P) : (ψ.comp β).IsPiWeakLift Φ π Q := by
  filter_upwards [(isWeakLift_iff_forall.1 hψ).2, hβ] with v hψ ⟨t, ht, hP⟩
  exact ⟨t, ht, fun w hw ↦ by simpa using hψ _ (hP w hw) w hw⟩

/-! ### Lifts along composites with products -/

variable {ρ : Representation ℂ (GL (Fin k) (FiniteAdeleRing O F)) U}
  {φ : ∀ i, LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ k))
    (1 : W →* Aut (coordinateHopfAlgebra ℂ (n i)))}

/-- **From lifts of a family to lifts of one representation.** Let the `π i` be weak lifts of `ρ`
along L-homomorphisms `φ i`. Then a weak lift of the family `π` along `β` is a weak lift of `ρ`
along `β ∘ (φ i)ᵢ`. If the family is nonempty, then the hypothesis that `ρ` has Satake parameters at
almost all places follows from the others. -/
theorem IsPiWeakLift.comp_pi (hβ : β.IsPiWeakLift Φ π P) (hφ : ∀ i, (φ i).IsWeakLift Φ ρ (π i))
    (hρ : ∀ᶠ v in cofinite, ∃ t, ρ.HasSatakeParameterAt v t) :
    (β.comp (pi φ)).IsWeakLift Φ ρ P := by
  refine isWeakLift_iff_forall.2 ⟨hρ, ?_⟩
  filter_upwards [(isPiWeakLift_iff_forall.1 hβ).2,
    eventually_all.2 fun i ↦ (isWeakLift_iff_forall.1 (hφ i)).2] with v hβ hφ t ht w hw
  simpa using hβ _ (fun i ↦ hφ i t ht w hw) w hw

/-- **Lifting along a composite with a product.** Let the `π i` be weak lifts of `ρ` along
L-homomorphisms `φ i`, and suppose that at almost all places there are Frobenius elements and `ρ`
has Satake parameters; for a nonempty family the latter is automatic. Then `P` is a weak lift of `ρ`
along `β ∘ (φ i)ᵢ` exactly if it is a weak lift of the family `π` along `β`. In particular, the weak
lifts of `ρ` along the direct sum of the `φ i` are the representations with the Satake parameters of
the isobaric sum of the `π i` at almost all places. -/
theorem isWeakLift_comp_pi_iff (hφ : ∀ i, (φ i).IsWeakLift Φ ρ (π i))
    (hρ : ∀ᶠ v in cofinite, ∃ t, ρ.HasSatakeParameterAt v t)
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty) :
    (β.comp (pi φ)).IsWeakLift Φ ρ P ↔ β.IsPiWeakLift Φ π P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_pi hφ hρ⟩
  filter_upwards [isWeakLift_iff.1 h,
    eventually_all.2 fun i ↦ (isWeakLift_iff_forall.1 (hφ i)).2, hΦ] with v ⟨t, ht, h⟩ hφ ⟨w₀, hw₀⟩
  refine ⟨fun i ↦ (φ i).generalLinearHom (t, w₀), fun i ↦ hφ i t ht w₀ hw₀, fun w hw ↦ ?_⟩
  refine (h w hw).congr_isConj ?_
  rw [generalLinearHom_comp_pi_apply]
  exact β.piGeneralLinearHom.toMonoidHom.map_isConj <| (Prod.isConj_iff _ _).2
    ⟨Pi.isConj_iff.2 fun i ↦ (hφ i t ht w hw).isConj (hφ i t ht w₀ hw₀), .refl w⟩

end Finite

/-! ### Direct sums and tensor products -/

section Forms

variable [Fintype ι] [DecidableEq ι] {Φ : HeightOneSpectrum O → Set W}
  {π : ∀ i, Representation ℂ (GL (Fin (n i)) (FiniteAdeleRing O F)) (V i)}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V'}

/-- **Weak lifts along the direct sum.** At almost all places where there are Frobenius elements,
the Satake parameter of `P` is the block diagonal matrix of Satake parameters of the `π i`. -/
theorem isPiWeakLift_blockDiagonal_iff {e : (Σ i, Fin (n i)) ≃ Fin m} :
    (blockDiagonal ℂ W e).IsPiWeakLift Φ π P ↔ ∀ᶠ v in cofinite, ∃ t : ∀ i, GL (Fin (n i)) ℂ,
      (∀ i, (π i).HasSatakeParameterAt v (t i)) ∧ ((Φ v).Nonempty →
        P.HasSatakeParameterAt v (e.reindexGL ℂ (blockDiagonal'GL ℂ (fun i ↦ Fin (n i)) t))) := by
  simp only [isPiWeakLift_iff, piGeneralLinearHom_blockDiagonal_apply, Set.Nonempty,
    forall_exists_index]

/-- **Weak lifts along the tensor product.** At almost all places where there are Frobenius
elements, the Satake parameter of `P` is the Kronecker product of Satake parameters of the `π i`. -/
theorem isPiWeakLift_kroneckerPi_iff {e : (∀ i, Fin (n i)) ≃ Fin m} :
    (kroneckerPi ℂ W e).IsPiWeakLift Φ π P ↔ ∀ᶠ v in cofinite, ∃ t : ∀ i, GL (Fin (n i)) ℂ,
      (∀ i, (π i).HasSatakeParameterAt v (t i)) ∧ ((Φ v).Nonempty → P.HasSatakeParameterAt v
        (e.reindexGL ℂ (GeneralLinearGroup.kroneckerPiHom ℂ (fun i ↦ Fin (n i)) t))) := by
  simp only [isPiWeakLift_iff, piGeneralLinearHom_kroneckerPi_apply, Set.Nonempty,
    forall_exists_index]

end Forms

end TauCeti.Langlands.LHom
