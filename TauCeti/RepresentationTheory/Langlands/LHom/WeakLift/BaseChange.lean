/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.BaseChange
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Basic
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.WeakBaseChange.Basic
import TauCeti.Algebra.Group.Conj.Prod
import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.Global
import TauCeti.RepresentationTheory.Langlands.LHom.Unramified.Basic

/-!
# Weak lifts commute with weak base change

Let `φ` be an L-homomorphism over `W` from the L-group of `GL_n` to the L-group of `GL_m`, and let
`ι : W' → W` be a homomorphism that maps, at almost all places `w`, the Frobenius elements at `w` to
`f`-th powers of Frobenius elements at the place `v` below `w`, modulo the kernel of the cocycle of
`φ`, where `f` is the residue degree of `w`. The restriction map `G_L → G_K` for an extension `L/K`
of number fields is an example. Let `P` be a weak lift of a representation `π` of `GL_n` along `φ`,
and let `π'` be a weak base change of `π` to `L`. We prove that a representation `P'` of `GL_m` over
the finite adeles of `L` is a weak lift of `π'` along the restriction of `φ` to `W'` exactly if it
is a weak base change of `P`:

```text
  π  ── base change ──▸ π'
  │                     │
  φ                  φ|_{W'}
  ▾                     ▾
  P  ── base change ──▸ P'
```

In particular symmetric powers, or any other functorial lifts, commute with base change at almost
all places. At a place `w` with residue degree `f` over `v` the reason is the identity
`φ(t, σ) ^ f = φ(t ^ f, σ ^ f)` for a Frobenius element `σ` at `v`: a Frobenius element at `w` maps
to `σ ^ f` up to inertia, and `φ` is trivial on inertia at almost all places.

The results hold for all representations. They say nothing about the existence of the weak lifts
and weak base changes, or about automorphy.

## Main results

* `TauCeti.Langlands.LHom.IsWeakLift.isWeakLift_comap_iff_isWeakBaseChange`: the statement for
  arbitrary `W` and `W'`, if at almost all places `w` there are Frobenius elements and `ι` maps them
  to `f`-th powers of Frobenius elements at `v` modulo the kernel of the cocycle of `φ`.
* `TauCeti.Langlands.LHom.eventually_exists_mem_frobeniusSet_mul_inv_pow_mem_ker_cocycle`: for
  absolute Galois groups of number fields this condition holds.
* `TauCeti.Langlands.LHom.IsWeakLift.isWeakLift_comap_mapOfAlgebra_iff_isWeakBaseChange`: the
  statement for the Galois form of the L-group.
* `TauCeti.Langlands.isWeakBaseChange_iff_forall_hasSatakeParameterAt_comp`: if `P` corresponds to a
  homomorphism `r : W → GL_m(ℂ)` and `ι` satisfies the same condition modulo the kernel of `r`, then
  the weak base changes of `P` are the representations that correspond to `r ∘ ι`.
* `TauCeti.Langlands.isWeakBaseChange_iff_forall_mem_frobeniusSet`: if `P` corresponds to a complex
  representation `r` of `G_K`, then the weak base changes of `P` are the representations that
  correspond to the restriction of `r` to `G_L`.

## References

* A. Borel, *Automorphic L-functions*, §15.
* R. P. Langlands, *Base change for GL(2)*.
-/

public section

open CategoryTheory Filter IsDedekindDomain Matrix NumberField SemidirectProduct Topology
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace TauCeti.Langlands

namespace LHom

section General

variable {O O' F F' : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O]
  [CommRing O'] [IsDedekindDomain O'] [Ring.HasFiniteQuotients O'] [Field F] [Algebra O F]
  [IsFractionRing O F] [Field F'] [Algebra O' F'] [IsFractionRing O' F'] [Algebra O O']
  [Algebra.IsIntegral O O']
  {V V' U U' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U'] {m n : ℕ}
  {W W' : Type*} [Group W] [TopologicalSpace W] [Group W'] [TopologicalSpace W']
  {φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (1 : W →* Aut (coordinateHopfAlgebra ℂ m))}
  {ι : W' →ₜ* W} {Φ : HeightOneSpectrum O → Set W} {Ψ : HeightOneSpectrum O' → Set W'}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V'}
  {π' : Representation ℂ (GL (Fin n) (FiniteAdeleRing O' F')) U}
  {P' : Representation ℂ (GL (Fin m) (FiniteAdeleRing O' F')) U'}

/-- **Weak lifts commute with weak base change.** Let `ι : W' → W` map, at almost all places `w`,
every Frobenius element at `w` to the `f`-th power of a Frobenius element at the place `v` below
`w`, modulo the kernel of the cocycle of `φ`, where `f` is the residue degree of `w`. Let `P` be a
weak lift of `π` along `φ` and `π'` a weak base change of `π`. If there are Frobenius elements at
almost all `w`, then `P'` is a weak lift of `π'` along the pull-back of `φ` to `W'` exactly if it is
a weak base change of `P`. -/
theorem IsWeakLift.isWeakLift_comap_iff_isWeakBaseChange [FaithfulSMul O O']
    (hP : φ.IsWeakLift Φ π P) (hπ : π.IsWeakBaseChange π')
    (hΨ : ∀ᶠ w in cofinite, ∀ τ ∈ Ψ w, ∃ σ ∈ Φ (w.under O),
      ι τ * (σ ^ w.asIdeal.inertiaDeg O)⁻¹ ∈ φ.cocycle.ker)
    (hne : ∀ᶠ w in cofinite, (Ψ w).Nonempty) :
    -- The trivial action of `W` pulls back to the trivial action of `W'` by definition.
    IsWeakLift (φ.comap ι) Ψ π' P' ↔ P.IsWeakBaseChange P' := by
  rw [isWeakLift_iff, Representation.isWeakBaseChange_iff]
  refine eventually_congr ?_
  filter_upwards [(HeightOneSpectrum.tendsto_under_cofinite O O').eventually (isWeakLift_iff.1 hP),
    Representation.isWeakBaseChange_iff.1 hπ, hΨ, hne]
    with w ⟨t, ht, hP⟩ ⟨t', ht', hπ'⟩ hΨ ⟨τ₀, hτ₀⟩
  have hπ' := hπ'.congr_isConj ((ht'.isConj ht).pow (w.asIdeal.inertiaDeg O))
  -- the value of `φ` at a Frobenius element at `w` is the `f`-th power of its value at one at `v`
  have key {σ : W} {τ : W'} (h : ι τ * (σ ^ w.asIdeal.inertiaDeg O)⁻¹ ∈ φ.cocycle.ker) :
      φ.generalLinearHom (t ^ w.asIdeal.inertiaDeg O, ι τ) =
        φ.generalLinearHom (t, σ) ^ w.asIdeal.inertiaDeg O := by
    rw [φ.generalLinearHom_congr_of_mul_inv_mem_ker h, ← map_pow, Prod.pow_mk]
  simp only [generalLinearHom_comap_apply]
  refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun ⟨s, hs, h⟩ ↦ ⟨_, hπ', fun τ hτ ↦ ?_⟩⟩
  · obtain ⟨σ, hσ, hστ⟩ := hΨ τ₀ hτ₀
    refine ⟨_, hP σ hσ, key hστ ▸ (h τ₀ hτ₀).congr_isConj ?_⟩
    exact φ.generalLinearHom.toMonoidHom.map_isConj <|
      (Prod.isConj_iff _ _).2 ⟨hs.isConj hπ', .refl _⟩
  · obtain ⟨σ, hσ, hστ⟩ := hΨ τ hτ
    rw [key hστ]
    exact h.congr_isConj ((hs.isConj (hP σ hσ)).pow _)

/-- **Base change and restriction of homomorphisms `r : W → GL_m(ℂ)`.** Let `ι : W' → W` map, at
almost all places `w`, every Frobenius element at `w` to the `f`-th power of a Frobenius element at
the place `v` below `w`, modulo the kernel of `r`, where `f` is the residue degree of `w`. Let `P`
correspond to `r`: at almost all places `v`, the Satake parameter of `P` is the class of `r(σ)` for
the Frobenius elements `σ` at `v`. If there are Frobenius elements at almost all `w`, then the weak
base changes of `P` are the representations that correspond to `r ∘ ι`. -/
theorem _root_.TauCeti.Langlands.isWeakBaseChange_iff_forall_hasSatakeParameterAt_comp
    [FaithfulSMul O O'] {r : W →ₜ* GL (Fin m) ℂ}
    (hP : ∀ᶠ v in cofinite, ∀ σ ∈ Φ v, P.HasSatakeParameterAt v (r σ))
    (hΨ : ∀ᶠ w in cofinite, ∀ τ ∈ Ψ w, ∃ σ ∈ Φ (w.under O),
      ι τ * (σ ^ w.asIdeal.inertiaDeg O)⁻¹ ∈ r.ker)
    (hne : ∀ᶠ w in cofinite, (Ψ w).Nonempty) :
    P.IsWeakBaseChange P' ↔
      ∀ᶠ w in cofinite, ∀ τ ∈ Ψ w, P'.HasSatakeParameterAt w (r (ι τ)) := by
  -- `P` is a weak lift of the trivial representation of the trivial group `GL₀` along `r`.
  let π : Representation ℂ (GL (Fin 0) (FiniteAdeleRing O F)) ℂ := 1
  let π' : Representation ℂ (GL (Fin 0) (FiniteAdeleRing O' F')) ℂ := 1
  have hπ : π.IsWeakBaseChange π' :=
    Representation.isWeakBaseChange_iff.2 <| .of_forall fun w ↦ ⟨1,
      Representation.hasSatakeParameterAt_fin_zero_iff.2 inferInstance,
      Representation.hasSatakeParameterAt_fin_zero_iff.2 inferInstance⟩
  rw [← ((isWeakLift_ofContinuousMonoidHom_fin_zero_iff (π := π)).2
      hP).isWeakLift_comap_iff_isWeakBaseChange hπ
      (by simpa only [ofContinuousMonoidHom_cocycle_ker] using hΨ) hne, ofContinuousMonoidHom_comap]
  exact isWeakLift_ofContinuousMonoidHom_fin_zero_iff

end General

section Galois

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]
  [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]

universe u

variable (L) in
/-- **Frobenius elements under restriction, modulo the kernel of an L-homomorphism.** Let `φ` be an
L-homomorphism over the absolute Galois group of a subfield `K` of a number field `L`, with
coefficients in a normed ring such as `ℂ` (`NormSMulClass ℤ E`), with target of finite type and with
an action of a finite quotient on the target, admissible or not. For almost all finite places `w` of
`L`, the restriction of a Frobenius element at `w` is the `f`-th power of a Frobenius element at the
place below `w`, modulo the kernel of the cocycle of `φ`, where `f` is the residue degree of `w`. -/
theorem eventually_exists_mem_frobeniusSet_mul_inv_pow_mem_ker_cocycle {E : Type u}
    [NormedCommRing E] [NormSMulClass ℤ E] {A B : _root_.CommHopfAlgCat.{u} E}
    [Algebra.FiniteType E B] {σ₁ : Field.absoluteGaloisGroup K →* Aut A}
    {σ₂ : Field.absoluteGaloisGroup K →* Aut B} (φ : LHom σ₁ σ₂)
    (hσ₂ : (σ₂.ker : Set (Field.absoluteGaloisGroup K)) ∈ 𝓝 1) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 L) in cofinite, ∀ τ ∈ GaloisRep.frobeniusSet {w},
      ∃ σ ∈ GaloisRep.frobeniusSet {w.under (𝓞 K)},
        Field.absoluteGaloisGroup.mapOfAlgebra K L τ * (σ ^ w.asIdeal.inertiaDeg (𝓞 K))⁻¹ ∈
          φ.cocycle.ker := by
  have : CharZero K := RingHom.charZero (algebraMap K L)
  have : NumberField K := NumberField.of_tower ℚ L K
  have h := LGroup.eventually_isUnramifiedOn_inertiaGroup φ.rightHom_comp_pointHom
    (φ.pointHom.continuous_toFun.comp continuous_inr).continuousAt hσ₂
  simp only [isUnramifiedOn_pointHom_iff] at h
  filter_upwards [(HeightOneSpectrum.tendsto_under_cofinite (𝓞 K) (𝓞 L)).eventually h]
    with w hw τ hτ
  exact GaloisRep.exists_mem_frobeniusSet_mapOfAlgebra_mul_inv_pow_mem hw hτ

variable [NumberField K] {V V' U U' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
  [Module ℂ V'] [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U'] {m n : ℕ}
  {φ : LHom (1 : Field.absoluteGaloisGroup K →* Aut (coordinateHopfAlgebra ℂ n))
    (1 : Field.absoluteGaloisGroup K →* Aut (coordinateHopfAlgebra ℂ m))}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 K) K)) V}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing (𝓞 K) K)) V'}
  {π' : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 L) L)) U}
  {P' : Representation ℂ (GL (Fin m) (FiniteAdeleRing (𝓞 L) L)) U'}

/-- **Weak lifts commute with weak base change: the Galois form.** Let `L/K` be an extension of
number fields and `φ` an L-homomorphism over `G_K` from the L-group of `GL_n` to that of `GL_m`. Let
`P` be a weak lift of `π` along `φ` and `π'` a weak base change of `π` to `L`. Then `P'` is a weak
lift of `π'` along the restriction of `φ` to `G_L` exactly if it is a weak base change of `P`. -/
theorem IsWeakLift.isWeakLift_comap_mapOfAlgebra_iff_isWeakBaseChange
    (hP : φ.IsWeakLift (fun v ↦ GaloisRep.frobeniusSet {v}) π P) (hπ : π.IsWeakBaseChange π') :
    -- The trivial action of `G_K` pulls back to the trivial action of `G_L` by definition.
    IsWeakLift (φ.comap (Field.absoluteGaloisGroup.mapOfAlgebra K L))
        (fun w ↦ GaloisRep.frobeniusSet {w}) π' P' ↔ P.IsWeakBaseChange P' :=
  hP.isWeakLift_comap_iff_isWeakBaseChange hπ
    (φ.eventually_exists_mem_frobeniusSet_mul_inv_pow_mem_ker_cocycle L (by simp))
    (.of_forall fun w ↦ GaloisRep.exists_mem_frobeniusSet_singleton w)

end Galois

end LHom

/-- **Base change and restriction of Galois representations.** Let `L/K` be an extension of number
fields and `r : G_K → GL_m(ℂ)` a continuous homomorphism. Let `P` be a representation of
`GL_m(𝔸_Kᶠ)` that corresponds to `r`: at almost all places `v`, the class of `r(Fr_v)` is the Satake
parameter of `P`. Then the weak base changes of `P` to `L` are the representations of `GL_m(𝔸_Lᶠ)`
that correspond to the restriction of `r` to `G_L`. -/
theorem isWeakBaseChange_iff_forall_mem_frobeniusSet {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)] {V V' : Type*} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {m : ℕ}
    {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing (𝓞 K) K)) V}
    {P' : Representation ℂ (GL (Fin m) (FiniteAdeleRing (𝓞 L) L)) V'}
    {r : Field.absoluteGaloisGroup K →ₜ* GL (Fin m) ℂ}
    (hP : ∀ᶠ v in cofinite, ∀ σ ∈ GaloisRep.frobeniusSet {v}, P.HasSatakeParameterAt v (r σ)) :
    P.IsWeakBaseChange P' ↔ ∀ᶠ w in cofinite, ∀ τ ∈ GaloisRep.frobeniusSet {w},
      P'.HasSatakeParameterAt w (r (Field.absoluteGaloisGroup.mapOfAlgebra K L τ)) := by
  refine isWeakBaseChange_iff_forall_hasSatakeParameterAt_comp hP ?_
    (.of_forall fun w ↦ GaloisRep.exists_mem_frobeniusSet_singleton w)
  simpa only [LHom.ofContinuousMonoidHom_cocycle_ker] using
    (LHom.ofContinuousMonoidHom 0 r).eventually_exists_mem_frobeniusSet_mul_inv_pow_mem_ker_cocycle
      L (by simp)

end TauCeti.Langlands
