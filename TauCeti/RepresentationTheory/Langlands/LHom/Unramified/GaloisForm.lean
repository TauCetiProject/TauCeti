/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Decomposition
public import TauCeti.RepresentationTheory.Langlands.LHom.Unramified.Basic
import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.Global

/-!
# The Galois form of an L-homomorphism and its inflation to the Weil group

Let `F` be a number field with absolute Galois group `Γ = Gal(Fᵃˡᵍ/F)`, and let `φ` be an
L-homomorphism from `H` to `G` for the Galois form of the L-group, with crossed cocycle `a`. Its
pull-back `φ_W` along `W_F → Γ` is an L-homomorphism for the Weil form, the *inflation* of `φ`. At a
finite place `v` of `F` the local Weil map of an embedding `Fˢ → (F_v)ˢ` restricts `φ_W` to an
L-homomorphism `φ_{W,v}` over the local Weil group `W_{F_v}`.

Let `L/F` be a finite Galois extension in `Fᵃˡᵍ` such that `a` is trivial on `Gal(Fᵃˡᵍ/L)`. Then
`φ_W` is unramified at every finite place `v` that is unramified in `L`. If moreover `Γ` acts on `H`
and `G` through `Gal(L/F)`, then `φ` induces a homomorphism
`φ_L : H(E) ⋊ Gal(L/F) → G(E) ⋊ Gal(L/F)`, and `φ_{W,v}` is `φ_L` with `w` sent to `Fr ^ deg w`, for
an arithmetic Frobenius element `Fr` at a prime of `L` above `v`. In particular, on the coset of the
Frobenius elements of `W_{F_v}`, which contains the Satake parameters, `φ_{W,v}` is the restriction
of `φ_L` to the coset of `Fr`. Such an extension `L` exists if the coefficients are complex, `G` is
of finite type and an open subgroup of `Γ` acts trivially on `H` and `G`.

## Main results

* `TauCeti.Langlands.LHom.ker_weilDegree_le_ker_cocycle_comap_localWeilMap`: the inflation is
  unramified at the places that are unramified in `L`.
* `TauCeti.Langlands.LHom.exists_isArithFrobAt_pointHom_comap_localWeilMap_mk`: at these places
  `φ_{W,v}` is `φ_L` at the powers of a Frobenius element.
* `TauCeti.Langlands.LHom.exists_fixingSubgroup_le_ker_cocycle`: the existence of `L`.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§8 and 15.
* J. Arthur, *The principle of functoriality*, Bull. Amer. Math. Soc. 40 (2003), §4.
-/

public section

noncomputable section

open CategoryTheory IsDedekindDomain NumberField SemidirectProduct TauCeti.ClassFieldTheory Topology

namespace TauCeti.Langlands.LHom

universe u

section NumberField

variable {F : Type} [Field F] [NumberField F] {E : Type u} [CommRing E] [TopologicalSpace E]
  {A B : _root_.CommHopfAlgCat.{u} E} {v : HeightOneSpectrum (𝓞 F)}
  (j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
  {L : IntermediateField F (AlgebraicClosure F)} [NumberField L]

/-- **The inflation of a Galois form is unramified outside the ramification of `L`.** Let the
crossed cocycle of `φ` be trivial on the Galois group of a finite extension `L/F`. Then the
restriction of the inflation of `φ` to a finite place `v` that is unramified in `L` is trivial on
the elements of degree `0` of the local Weil group, which are those of inertia. By
`TauCeti.Langlands.LHom.isUnramifiedOn_pointHom_iff` this says that it is unramified on inertia. -/
theorem ker_weilDegree_le_ker_cocycle_comap_localWeilMap
    {σ : Field.absoluteGaloisGroup F →* Aut A} {τ : Field.absoluteGaloisGroup F →* Aut B}
    (φ : LHom σ τ) (hφ : L.fixingSubgroup ≤ φ.cocycle.ker)
    (hv : v ∉ Chebotarev.ramifiedPrimes F L) :
    (weilDegree (v.adicCompletion F)).ker ≤
      ((φ.comap (globalWeilToAbsoluteGaloisGroup F)).comap j.localWeilMap).cocycle.ker :=
  fun w hw ↦ by
    rw [CrossedCocycle.mem_ker, comap_cocycle_apply, comap_cocycle_apply, ← CrossedCocycle.mem_ker]
    exact hφ (j.globalWeilToAbsoluteGaloisGroup_localWeilMap_mem_fixingSubgroup hv hw)

variable [IsTopologicalSemiring E] [Normal F L]

-- `Field.absoluteGaloisGroup F` is `Gal(Fᵃˡᵍ/F)` by definition only. The composites below are
-- given the domain `Field.absoluteGaloisGroup F`, over which `φ` is an L-homomorphism.
/-- The restriction of automorphisms from `Fᵃˡᵍ` to `L`. -/
local notation "res" => AlgEquiv.restrictNormalHom (K₁ := AlgebraicClosure F) L

/-- **The inflation of a Galois form at the Frobenius elements.** Let `L/F` be a finite Galois
extension such that `φ` is an L-homomorphism for actions of `Gal(L/F)` that is unramified on
`Gal(Fᵃˡᵍ/L)`, and let `φ_L` be the homomorphism of the L-groups over `Gal(L/F)` that it induces. If
`v` is unramified in `L`, then there is an arithmetic Frobenius element `Fr` at a prime of `L` above
`v` such that the restriction to `v` of the inflation of `φ` maps `(h, w)` to `(g, w)`, where `g` is
the component in `G` of `φ_L (h, Fr ^ deg w)`. For the elements `w` of degree `1` this is the map
that `φ_L` induces from the coset of `Fr` to the coset of `Fr`. -/
theorem exists_isArithFrobAt_pointHom_comap_localWeilMap_mk {σ : Gal(L/F) →* Aut A}
    {τ : Gal(L/F) →* Aut B} {φ : LHom (σ.comp (M := Field.absoluteGaloisGroup F) res)
      (τ.comp (M := Field.absoluteGaloisGroup F) res)}
    (hφ : LGroup.IsUnramifiedOn
      (φ.pointHom : LGroup (σ.comp (M := Field.absoluteGaloisGroup F) res) E →*
        LGroup (τ.comp (M := Field.absoluteGaloisGroup F) res) E)
      (MonoidHom.ker (G := Field.absoluteGaloisGroup F) res))
    (hv : v ∉ Chebotarev.ramifiedPrimes F L) :
    ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.under (𝓞 F) = v.asIdeal ∧ ∃ Fr : Gal(L/F),
      IsArithFrobAt (𝓞 F) Fr P ∧ ∀ (h : WithConv (A →ₐ[E] E)) (w : WeilGroup (v.adicCompletion F)),
        ((φ.comap (globalWeilToAbsoluteGaloisGroup F)).comap j.localWeilMap).pointHom ⟨h, w⟩ =
          ⟨(hφ.descend (AlgEquiv.restrictNormalHom_surjective _)
            ⟨h, Fr ^ (weilDegree _ w).toAdd⟩).left, w⟩ := by
  obtain ⟨P, hP, hPv, Fr, hFr, h⟩ :=
    j.exists_isArithFrobAt_restrictNormalHom_localWeilMap_eq_zpow L hv
  refine ⟨P, hP, hPv, Fr, hFr, fun g w ↦ ?_⟩
  rw [← h w, comap_comap]
  exact pointHom_comap_mk hφ _ ((globalWeilToAbsoluteGaloisGroup F).comp j.localWeilMap) g w

end NumberField

/-- **Finite level.** Let `φ` be an L-homomorphism for the Galois form of the L-group of a field
`F`, with coefficients such as `ℂ` (`NormSMulClass ℤ E`) and with target of finite type. If an open
subgroup of the Galois group acts trivially on both groups, then there is a finite normal
extension `L/F` such that both actions and the crossed cocycle of `φ` are trivial on
`Gal(Fᵃˡᵍ/L)`. -/
theorem exists_fixingSubgroup_le_ker_cocycle {F : Type*} [Field F] {E : Type u} [NormedCommRing E]
    [NormSMulClass ℤ E] {A B : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E B]
    {σ : Field.absoluteGaloisGroup F →* Aut A} {τ : Field.absoluteGaloisGroup F →* Aut B}
    (φ : LHom σ τ) (hσ : (σ.ker : Set (Field.absoluteGaloisGroup F)) ∈ 𝓝 1)
    (hτ : (τ.ker : Set (Field.absoluteGaloisGroup F)) ∈ 𝓝 1) :
    ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ Normal F L ∧
      L.fixingSubgroup ≤ σ.ker ∧ L.fixingSubgroup ≤ τ.ker ∧ L.fixingSubgroup ≤ φ.cocycle.ker := by
  obtain ⟨M, _, -, hM⟩ := LGroup.exists_isUnramifiedOn_fixingSubgroup φ.rightHom_comp_pointHom
    (φ.pointHom.continuous.comp (by fun_prop)).continuousAt hτ
  obtain ⟨L, hL, hL', h⟩ := (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F) _).mp
    (Filter.inter_mem (Filter.inter_mem hσ hτ) (M.fixingSubgroup_isOpen.mem_nhds (one_mem _)))
  exact ⟨L, hL, hL', fun _ hx ↦ (h hx).1.1, fun _ hx ↦ (h hx).1.2,
    fun _ hx ↦ φ.isUnramifiedOn_pointHom_iff.1 hM (h hx).2⟩

end TauCeti.Langlands.LHom
