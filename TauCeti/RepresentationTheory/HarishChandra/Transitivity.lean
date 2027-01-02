/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.SubquotientComp
public import TauCeti.RepresentationTheory.HarishChandra.Basic
import TauCeti.RepresentationTheory.Induction.Transitivity
import TauCeti.RepresentationTheory.Stabilizer

/-!
# Transitivity of Harish-Chandra induction and restriction

Let `Q` be a subgroup of a group `G` with a surjective homomorphism `πQ : Q →* M`, and let `S` be a
subgroup of `M` with a homomorphism `πS : S →* L`. In the motivating case `G` is a finite reductive
group, `Q = M ⋉ V` is a parabolic subgroup with its projection onto a Levi factor `M`, and
`S = L ⋉ W` is a parabolic subgroup of `M` with its projection onto a Levi factor `L`. The preimage
`P = {q ∈ Q | πQ q ∈ S}` with the homomorphism `π : P →* L`, `π q = πS (πQ q)`, is then the
parabolic subgroup `P = S ⋉ V` of `G`, with Levi factor `L`. This file proves that Harish-Chandra
induction and restriction are transitive: there are natural isomorphisms

* `R^G_{M⊂Q} ∘ R^M_{L⊂S} ≅ R^G_{L⊂P}`, given by `⟦g ⊗ₜ ⟦πQ q ⊗ₜ a⟧⟧ ↦ ⟦q * g ⊗ₜ a⟧` in Mathlib's
  convention for induced representations;
* `*R^M_{L⊂S} ∘ *R^G_{M⊂Q} ≅ *R^G_{L⊂P}`, which is the identity on vectors: the vectors of `N^V`
  fixed by `W` are the vectors of `N` fixed by `ker π = W ⋉ V`.

They hold for every commutative coefficient ring and with no finiteness assumption. The isomorphism
for induction requires only `πQ` to be surjective; the isomorphism for restriction requires both
`πQ` and `πS` to be surjective. When both are surjective, the two isomorphisms correspond to each
other under the adjunctions `R ⊣ *R`, and, when moreover the subgroups have finite index and the
kernels are finite of invertible order, also under the adjunctions `*R ⊣ R`.

The relation between `π`, `πQ` and `πS` is the hypothesis `π.IsSubquotientComp πQ πS`, so that the
results apply to a subgroup `P` of `G` and a projection `π` given in some other way.
`MonoidHom.subquotientComp πQ πS` is always such a `π`. The index of `P` and the order of `ker π`
are then given by `MonoidHom.IsSubquotientComp.index_eq` and
`MonoidHom.IsSubquotientComp.natCard_ker`.

## Main definitions

* `TauCeti.Rep.harishChandraIndCompIso k H hQ`: the isomorphism
  `R^G_{M⊂Q} ∘ R^M_{L⊂S} ≅ R^G_{L⊂P}`.
* `TauCeti.Rep.harishChandraResCompIso k H hQ hS`: the isomorphism
  `*R^M_{L⊂S} ∘ *R^G_{M⊂Q} ≅ *R^G_{L⊂P}`.

## Main statements

* `TauCeti.Rep.harishChandraIndCompIso_hom_app_hom_apply_mk_mk`,
  `TauCeti.Rep.harishChandraIndCompIso_hom_app_hom_apply_mk_mk_one`,
  `TauCeti.Rep.harishChandraIndCompIso_inv_app_hom_apply_mk`: the induction isomorphism on
  generators.
* `TauCeti.Rep.retract_harishChandraIndCompIso_hom_app_hom_apply`: the induction isomorphism
  followed by the projection onto the summand of the trivial coset.
* `TauCeti.Rep.coe_harishChandraResCompIso_hom_app_hom_apply`,
  `TauCeti.Rep.coe_harishChandraResCompIso_inv_app_hom_apply`: the restriction isomorphism on
  vectors.
* `TauCeti.Rep.harishChandraIndResAdjunction_homEquiv_comp_harishChandraResCompIso_hom_app`: the two
  isomorphisms correspond under the adjunctions `R ⊣ *R`.
* `TauCeti.Rep.harishChandraResIndAdjunction_homEquiv_symm_comp_harishChandraIndCompIso_hom_app`:
  the two isomorphisms correspond under the adjunctions `*R ⊣ R`.

## Implementation notes

When `πS` is surjective, the induction isomorphism is the isomorphism of left adjoints determined by
the restriction isomorphism, and it is computed on generators from the identity
`CategoryTheory.unit_conjugateEquiv` for the two units. In general the restriction isomorphism is
not available for `πS`. But `R^M_{L⊂S}` is inflation along `πS` followed by Harish-Chandra induction
through the identity of `S`, and `R^G_{L⊂P}` is inflation along `πS` followed by Harish-Chandra
induction through the homomorphism `P →* S` of `MonoidHom.IsSubquotientComp.toIntermediate`, the
composite of `πQ` and `MonoidHom.id S`. So `TauCeti.Rep.harishChandraIndCompIso` is the surjective
case for these two homomorphisms, composed with inflation along `πS`. The construction in the
surjective case and the proofs on generators follow those of `TauCeti.Rep.indFunctorCompIso`, the
isomorphism for induction in stages, in
`TauCeti.RepresentationTheory.Induction.Transitivity`.

## References

* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations*
  (2015), Proposition 9.5.
* F. Digne and J. Michel, *Representations of Finite Groups of Lie Type*, 2nd ed. (2020), §5.1.
-/

public section

open CategoryTheory Rep

universe t w u v v' v''

namespace TauCeti.Rep

variable (k : Type u) [CommRing k] {G : Type v} [Group G] {M : Type v'} [Group M]
  {L : Type v''} [Group L] {P Q : Subgroup G} {S : Subgroup M}
  {π : P →* L} {πQ : Q →* M} {πS : S →* L}

variable (H : π.IsSubquotientComp πQ πS) (hQ : Function.Surjective πQ)
  (hS : Function.Surjective πS)

include H in
/-- A vector fixed by the kernel of `π` is fixed by the kernel of `πQ`. -/
private theorem mem_invariants_ker_left (N : Rep.{max w u v v'} k G) {v : N}
    (hv : v ∈ Representation.invariants ((res P.subtype N).ρ.comp π.ker.subtype)) :
    v ∈ Representation.invariants ((res Q.subtype N).ρ.comp πQ.ker.subtype) := by
  have hle : πQ.ker.map Q.subtype ≤ π.ker.map P.subtype := by
    rw [H.map_ker_eq]
    exact Subgroup.map_mono (πQ.ker_le_comap _)
  rw [res_obj_ρ, Representation.invariants_comp_comp_subtype] at hv ⊢
  exact Representation.invariants_comp_subtype_antitone hle hv

include H in
/-- For a vector `v` fixed by the kernel of `πQ`, being fixed by the kernel of `π` is the same as
being fixed, as a vector of `*R^G_{M⊂Q}(N)`, by the kernel of `πS`. -/
private theorem mem_invariants_ker_iff (N : Rep.{max w u v v'} k G)
    (v : Representation.invariants ((res Q.subtype N).ρ.comp πQ.ker.subtype)) :
    (v : N) ∈ Representation.invariants ((res P.subtype N).ρ.comp π.ker.subtype) ↔
      v ∈ Representation.invariants ((res S.subtype
        ((harishChandraRes.{max w v'} k Q πQ hQ).obj N)).ρ.comp πS.ker.subtype) := by
  have hker : π.ker.map H.toIntermediate = πS.ker := by
    have h : π.ker = πS.ker.comap H.toIntermediate := by
      rw [MonoidHom.comap_ker, H.comp_toIntermediate]
    rw [h, Subgroup.map_comap_eq_self_of_surjective
      (H.isSubquotientComp_toIntermediate.surjective hQ Function.surjective_id)]
  -- The element `p` of `P` acts on `v`, through its image in `S`, as it does on `N`.
  have hρ (p : P) : Subtype.val (((harishChandraRes.{max w v'} k Q πQ hQ).obj N).ρ
      (H.toIntermediate p) v) = N.ρ p v :=
    (congrArg (fun m => Subtype.val (((harishChandraRes.{max w v'} k Q πQ hQ).obj N).ρ m v))
      (H.coe_toIntermediate_apply p)).trans
        (coe_kerInvariants_ρ_apply πQ hQ (res Q.subtype N) (Subgroup.inclusion H.le p) v)
  rw [← hker, ← Representation.invariants_comp_comp_subtype]
  refine (Representation.mem_invariants _ _).trans
    (Iff.trans ?_ (Representation.mem_invariants
      (V := (harishChandraRes.{max w v'} k Q πQ hQ).obj N) _ v).symm)
  exact forall_congr' fun p => (Eq.congr_left (hρ p).symm).trans Subtype.ext_iff.symm

/-- The `ker πS`-invariants of the `ker πQ`-invariants of `N` are the `ker π`-invariants of `N`,
as `k`-modules. -/
private noncomputable def harishChandraResCompLinearEquiv (N : Rep.{max w u v v'} k G) :
    (harishChandraRes.{max w v} k S πS hS).obj ((harishChandraRes.{max w v'} k Q πQ hQ).obj N)
      ≃ₗ[k] (harishChandraRes.{max w v'} k P π (H.surjective hQ hS)).obj N :=
  LinearEquiv.trans
    (M₂ := (Representation.invariants ((res P.subtype N).ρ.comp π.ker.subtype)).comap
      (Representation.invariants ((res Q.subtype N).ρ.comp πQ.ker.subtype)).subtype)
    (LinearEquiv.ofEq _ _ (Submodule.ext fun v => (mem_invariants_ker_iff k H hQ N v).symm))
    (Submodule.comapSubtypeEquivOfLe fun _ => mem_invariants_ker_left k H N)

/-- The linear equivalence `harishChandraResCompLinearEquiv` is the identity on the vectors of
`N`. -/
private theorem coe_harishChandraResCompLinearEquiv_apply (N : Rep.{max w u v v'} k G)
    (v : Representation.invariants ((res S.subtype
      ((harishChandraRes.{max w v'} k Q πQ hQ).obj N)).ρ.comp πS.ker.subtype)) :
    Subtype.val (harishChandraResCompLinearEquiv.{w} k H hQ hS N v) = (v.val.val : N) :=
  (Submodule.comapSubtypeEquivOfLe_apply_coe (fun _ => mem_invariants_ker_left k H N) _).trans
    (congrArg Subtype.val (LinearEquiv.coe_ofEq_apply
      (Submodule.ext fun v => (mem_invariants_ker_iff k H hQ N v).symm) v))

/-- The `ker πS`-invariants of the `ker πQ`-invariants of `N` are the `ker π`-invariants of `N`,
as representations of `L`. -/
private noncomputable def harishChandraResCompEquiv (N : Rep.{max w u v v'} k G) :
    ((harishChandraRes.{max w v} k S πS hS).obj
        ((harishChandraRes.{max w v'} k Q πQ hQ).obj N)).ρ.Equiv
      ((harishChandraRes.{max w v'} k P π (H.surjective hQ hS)).obj N).ρ :=
  Representation.Equiv.mk (harishChandraResCompLinearEquiv.{w} k H hQ hS N) fun l => by
    obtain ⟨⟨m, hm⟩, rfl⟩ := hS l
    obtain ⟨q, rfl⟩ := hQ m
    have hqP : (q : G) ∈ P := (H.coe_mem_iff q).2 hm
    refine LinearMap.ext fun v => Subtype.ext ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    refine (coe_harishChandraResCompLinearEquiv_apply.{w} k H hQ hS N _).trans ?_
    refine (congrArg (fun x => (Subtype.val x : N)) (coe_kerInvariants_ρ_apply πS hS (res S.subtype
      ((harishChandraRes.{max w v'} k Q πQ hQ).obj N)) ⟨πQ q, hm⟩ v)).trans ?_
    refine (coe_kerInvariants_ρ_apply πQ hQ (res Q.subtype N) q v.val).trans ?_
    rw [← H.apply_mk q hqP hm]
    refine Eq.trans ?_ (coe_kerInvariants_ρ_apply π (H.surjective hQ hS) (res P.subtype N)
      ⟨q, hqP⟩ (harishChandraResCompLinearEquiv.{w} k H hQ hS N v)).symm
    exact congrArg (N.ρ q) (coe_harishChandraResCompLinearEquiv_apply.{w} k H hQ hS N v).symm

/-- The equivalence `harishChandraResCompEquiv` is the identity on the vectors of `N`. -/
private theorem coe_harishChandraResCompEquiv_apply (N : Rep.{max w u v v'} k G)
    (v : Representation.invariants ((res S.subtype
      ((harishChandraRes.{max w v'} k Q πQ hQ).obj N)).ρ.comp πS.ker.subtype)) :
    Subtype.val (harishChandraResCompEquiv.{w} k H hQ hS N v) = (v.val.val : N) := by
  rw [harishChandraResCompEquiv]
  exact (congrArg Subtype.val (Representation.Equiv.mk_apply
    (W := (harishChandraRes.{max w v'} k P π (H.surjective hQ hS)).obj N) _ v)).trans
      (coe_harishChandraResCompLinearEquiv_apply.{w} k H hQ hS N v)

/-- **Harish-Chandra restriction is transitive.** If `π : P →* L` is the composite of the
subquotients `πQ : Q →* M` of `G` and `πS : S →* L` of `M`, both surjective, then restricting a
representation of `G` to `M` through `Q` and then to `L` through `S` is naturally isomorphic to
restricting it to `L` through `P`. -/
noncomputable def harishChandraResCompIso :
    harishChandraRes.{max w v'} k Q πQ hQ ⋙ harishChandraRes.{max w v} k S πS hS ≅
      harishChandraRes.{max w v'} k P π (H.surjective hQ hS) :=
  NatIso.ofComponents (fun N => mkIso (harishChandraResCompEquiv.{w} k H hQ hS N)) fun {N N'} f =>
    by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => Subtype.ext ?_))
    -- Both sides send the vector `v` of `N` to `f v`.
    rw [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.comp_apply]
    refine (congrArg Subtype.val (mkIso_hom_hom_apply
      (harishChandraResCompEquiv.{w} k H hQ hS N') _)).trans ?_
    refine (coe_harishChandraResCompEquiv_apply.{w} k H hQ hS N' _).trans ?_
    refine (congrArg Subtype.val (coe_harishChandraRes_map_hom_apply.{max w v} k S πS hS
      ((harishChandraRes.{max w v'} k Q πQ hQ).map f) v)).trans ?_
    refine (coe_harishChandraRes_map_hom_apply.{max w v'} k Q πQ hQ f v.val).trans ?_
    refine Eq.trans ?_ (coe_harishChandraRes_map_hom_apply.{max w v'} k P π (H.surjective hQ hS) f
      _).symm
    refine congrArg f.hom (Eq.symm ?_)
    exact (congrArg Subtype.val (mkIso_hom_hom_apply
      (harishChandraResCompEquiv.{w} k H hQ hS N) v)).trans
        (coe_harishChandraResCompEquiv_apply.{w} k H hQ hS N v)

/-- The isomorphism `TauCeti.Rep.harishChandraResCompIso` is the identity on the vectors of `N`. -/
@[simp↓]
theorem coe_harishChandraResCompIso_hom_app_hom_apply (N : Rep.{max w u v v'} k G)
    (v : Representation.invariants ((res S.subtype
      ((harishChandraRes.{max w v'} k Q πQ hQ).obj N)).ρ.comp πS.ker.subtype)) :
    Subtype.val (((harishChandraResCompIso.{w} k H hQ hS).hom.app N).hom v) = (v.val.val : N) := by
  rw [harishChandraResCompIso]
  refine (congrArg (fun f : (harishChandraRes.{max w v'} k Q πQ hQ ⋙
      harishChandraRes.{max w v} k S πS hS).obj N ⟶
        (harishChandraRes.{max w v'} k P π (H.surjective hQ hS)).obj N => Subtype.val (f.hom v))
    (NatIso.ofComponents_hom_app _ _ N)).trans ?_
  exact (congrArg Subtype.val (mkIso_hom_hom_apply
    (harishChandraResCompEquiv.{w} k H hQ hS N) v)).trans
      (coe_harishChandraResCompEquiv_apply.{w} k H hQ hS N v)

/-- The inverse of `TauCeti.Rep.harishChandraResCompIso` is the identity on the vectors of `N`. -/
@[simp↓]
theorem coe_harishChandraResCompIso_inv_app_hom_apply (N : Rep.{max w u v v'} k G)
    (v : Representation.invariants ((res P.subtype N).ρ.comp π.ker.subtype)) :
    (Subtype.val (Subtype.val (((harishChandraResCompIso.{w} k H hQ hS).inv.app N).hom v)) : N) =
      v := by
  refine (coe_harishChandraResCompIso_hom_app_hom_apply.{w} k H hQ hS N _).symm.trans ?_
  exact congrArg Subtype.val
    (hom_inv_apply _ _ ((harishChandraResCompIso.{w} k H hQ hS).app N) v)

/-! ### Induction -/

/-- The transitivity isomorphism for Harish-Chandra induction when `πS` is surjective, as the
isomorphism of left adjoints determined by `TauCeti.Rep.harishChandraResCompIso`. The general case
`TauCeti.Rep.harishChandraIndCompIso` applies it to the identity of `S`. -/
private noncomputable def harishChandraIndCompIsoOfSurjective :
    harishChandraInd.{max w v} k S πS ⋙ harishChandraInd.{max w v'} k Q πQ ≅
      harishChandraInd.{max w v'} k P π :=
  Adjunction.leftAdjointCompIso (harishChandraIndResAdjunction.{max w v} k S πS hS)
    (harishChandraIndResAdjunction.{max w v'} k Q πQ hQ)
    (harishChandraIndResAdjunction.{max w v'} k P π (H.surjective hQ hS))
    (harishChandraResCompIso.{w} k H hQ hS)

/-- The inverse of the transitivity isomorphism on the generators `⟦1 ⊗ₜ a⟧`, which are the images
of the vectors of `A` under the unit of `Rep.harishChandraIndResAdjunction`. -/
private theorem harishChandraIndCompIsoOfSurjective_inv_app_hom_apply_mk_one
    (A : Rep.{max w u v v'} k L) (a : A) :
    ((harishChandraIndCompIsoOfSurjective.{w} k H hQ hS).inv.app A).hom
        (Representation.IndV.mk P.subtype (res π A).ρ 1 a) =
      Representation.IndV.mk Q.subtype (res πQ (ind S.subtype (res πS A))).ρ 1
        (Representation.IndV.mk S.subtype (res πS A).ρ 1 a) := by
  have key := unit_conjugateEquiv
    ((harishChandraIndResAdjunction.{max w v} k S πS hS).comp
      (harishChandraIndResAdjunction.{max w v'} k Q πQ hQ))
    (harishChandraIndResAdjunction.{max w v'} k P π (H.surjective hQ hS))
    (harishChandraIndCompIsoOfSurjective.{w} k H hQ hS).inv A
  rw [harishChandraIndCompIsoOfSurjective, Adjunction.conjugateEquiv_leftAdjointCompIso_inv,
    Adjunction.comp_unit_app] at key
  have key := congrArg (fun f => Subtype.val (f.hom a)) key
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at key
  -- `key` is an identity of vectors of `R^G R^M (A)`. Evaluate the units, the restricted morphisms
  -- and the restriction isomorphism in it one at a time.
  let E := (harishChandraIndCompIsoOfSurjective.{w} k H hQ hS).inv.app A
  let mkQ := Representation.IndV.mk Q.subtype (res πQ (ind S.subtype (res πS A))).ρ 1
  refine (congrArg (fun x => E.hom x)
    (coe_harishChandraIndResAdjunction_unit_app_hom_apply.{max w v'} k P π (H.surjective hQ hS)
      A a).symm).trans ?_
  refine (coe_harishChandraRes_map_hom_apply.{max w v'} k P π (H.surjective hQ hS)
    E _).symm.trans ?_
  refine key.symm.trans ?_
  refine (coe_harishChandraResCompIso_hom_app_hom_apply.{w} k H hQ hS _ _).trans ?_
  refine (congrArg Subtype.val
    (coe_harishChandraRes_map_hom_apply.{max w v} k S πS hS _ _)).trans ?_
  refine (coe_harishChandraIndResAdjunction_unit_app_hom_apply.{max w v'} k Q πQ hQ _ _).trans ?_
  exact congrArg (fun x => mkQ x)
    (coe_harishChandraIndResAdjunction_unit_app_hom_apply.{max w v} k S πS hS A a)

/-- Harish-Chandra induction through a composite `σ ∘ φ` is inflation along `σ` followed by
Harish-Chandra induction through `φ`. -/
private noncomputable def harishChandraIndInflationIso {T : Type v'} [Group T] (φ : P →* T)
    (σ : T →* L) (h : σ.comp φ = π) :
    resFunctor.{max t u v} σ ⋙ harishChandraInd.{t} k P φ ≅ harishChandraInd.{t} k P π :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso ((MonoidHom.resFunctor_comp σ φ).symm.trans
      (congrArg (fun ψ => resFunctor.{max t u v} ψ) h))) (indFunctor k P.subtype)

/-- The components of `TauCeti.Rep.harishChandraIndInflationIso` are induced from the
identifications of the inflated representations. -/
private theorem harishChandraIndInflationIso_hom_app {T : Type v'} [Group T] (φ : P →* T)
    (σ : T →* L) (h : σ.comp φ = π) (A : Rep.{max t u v} k L) (e : res φ (res σ A) = res π A) :
    (harishChandraIndInflationIso.{t} k φ σ h).hom.app A = indMap P.subtype (eqToHom e) := by
  simp only [harishChandraIndInflationIso, harishChandraInd, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, eqToIso.hom, eqToHom_app, indFunctor_map]
  exact Category.id_comp _

/-- The isomorphism `TauCeti.Rep.harishChandraIndInflationIso` is the identity on generators. -/
private theorem harishChandraIndInflationIso_hom_app_hom_apply_mk {T : Type v'} [Group T]
    (φ : P →* T) (σ : T →* L) (h : σ.comp φ = π) (A : Rep.{max t u v} k L) (g : G) (a : A) :
    ((harishChandraIndInflationIso.{t} k φ σ h).hom.app A).hom
        (Representation.IndV.mk P.subtype (res φ (res σ A)).ρ g a) =
      Representation.IndV.mk P.subtype (res π A).ρ g a := by
  subst h
  -- Restricting along `σ` and then along `φ` is restricting along `σ.comp φ` by definition, as in
  -- `MonoidHom.resFunctor_comp`, so the transport `eqToHom e` is the identity morphism.
  have e : res φ (res σ A) = res (σ.comp φ) A := rfl
  have he : (eqToHom e).hom a = a :=
    (congrArg (fun f => f.hom a) (eqToHom_refl (res φ (res σ A)) rfl)).trans (Rep.id_apply _ a)
  rw [harishChandraIndInflationIso_hom_app.{t} k φ σ rfl A e]
  refine (indMap_hom_mk P.subtype (eqToHom e) g a).trans ?_
  exact congrArg (fun x => Representation.IndV.mk P.subtype (res (σ.comp φ) A).ρ g x) he

/-- The inverse of `TauCeti.Rep.harishChandraIndInflationIso` is the identity on generators. -/
private theorem harishChandraIndInflationIso_inv_app_hom_apply_mk {T : Type v'} [Group T]
    (φ : P →* T) (σ : T →* L) (h : σ.comp φ = π) (A : Rep.{max t u v} k L) (g : G) (a : A) :
    ((harishChandraIndInflationIso.{t} k φ σ h).inv.app A).hom
        (Representation.IndV.mk P.subtype (res π A).ρ g a) =
      Representation.IndV.mk P.subtype (res φ (res σ A)).ρ g a := by
  refine (congrArg (fun x => ((harishChandraIndInflationIso.{t} k φ σ h).inv.app A).hom x)
    (harishChandraIndInflationIso_hom_app_hom_apply_mk.{t} k φ σ h A g a).symm).trans ?_
  exact inv_hom_apply _ _ ((harishChandraIndInflationIso.{t} k φ σ h).app A) _

/-- **Harish-Chandra induction is transitive.** If `π : P →* L` is the composite of the
subquotients `πQ : Q →* M` of `G`, with `πQ` surjective, and `πS : S →* L` of `M`, then inducing a
representation of `L` to `M` through `S` and then to `G` through `Q` is naturally isomorphic to
inducing it to `G` through `P`. -/
noncomputable def harishChandraIndCompIso :
    harishChandraInd.{max w v} k S πS ⋙ harishChandraInd.{max w v'} k Q πQ ≅
      harishChandraInd.{max w v'} k P π :=
  -- Harish-Chandra induction through `πS` is inflation along `πS` followed by Harish-Chandra
  -- induction through the identity of `S`, which is surjective.
  (Functor.isoWhiskerRight (harishChandraIndInflationIso.{max w v} k (MonoidHom.id S) πS
      πS.comp_id).symm (harishChandraInd.{max w v'} k Q πQ)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (resFunctor.{max w u v v'} πS)
      (harishChandraIndCompIsoOfSurjective.{w} k H.isSubquotientComp_toIntermediate hQ
        Function.surjective_id) ≪≫
    harishChandraIndInflationIso.{max w v'} k H.toIntermediate πS H.comp_toIntermediate

/-- The inverse of `TauCeti.Rep.harishChandraIndCompIso` on the generators `⟦1 ⊗ₜ a⟧`. -/
private theorem harishChandraIndCompIso_inv_app_hom_apply_mk_one (A : Rep.{max w u v v'} k L)
    (a : A) :
    ((harishChandraIndCompIso.{w} k H hQ).inv.app A).hom
        (Representation.IndV.mk P.subtype (res π A).ρ 1 a) =
      Representation.IndV.mk Q.subtype (res πQ (ind S.subtype (res πS A))).ρ 1
        (Representation.IndV.mk S.subtype (res πS A).ρ 1 a) := by
  -- Follow the generator through the three isomorphisms composing `harishChandraIndCompIso`.
  let I := (harishChandraIndInflationIso.{max w v} k (MonoidHom.id S) πS πS.comp_id).hom.app A
  let F := (harishChandraInd.{max w v'} k Q πQ).map I
  let E := (harishChandraIndCompIsoOfSurjective.{w} k H.isSubquotientComp_toIntermediate hQ
    Function.surjective_id).inv.app (res πS A)
  have h1 := harishChandraIndInflationIso_inv_app_hom_apply_mk.{max w v'} k H.toIntermediate πS
    H.comp_toIntermediate A 1 a
  have h2 := harishChandraIndCompIsoOfSurjective_inv_app_hom_apply_mk_one.{w} k
    H.isSubquotientComp_toIntermediate hQ Function.surjective_id (res πS A) a
  have h3 := harishChandraIndInflationIso_hom_app_hom_apply_mk.{max w v} k (MonoidHom.id S) πS
    πS.comp_id A 1 a
  have h : (harishChandraIndCompIso.{w} k H hQ).inv.app A =
      (harishChandraIndInflationIso.{max w v'} k H.toIntermediate πS H.comp_toIntermediate).inv.app
        A ≫ E ≫ F := by
    simp only [harishChandraIndCompIso, Iso.trans_inv, NatTrans.comp_app,
      Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Iso.symm_inv, Functor.associator_inv_app, Category.assoc,
      Category.id_comp, E, F, I]
  rw [h]
  refine (Rep.comp_apply _ (E ≫ F) _).trans ((Rep.comp_apply E F _).trans ?_)
  refine (congrArg (fun x => F.hom (E.hom x)) h1).trans ((congrArg (fun x => F.hom x) h2).trans ?_)
  have hF : F = indMap Q.subtype ((resFunctor πQ).map I) :=
    harishChandraInd_map.{max w v'} k Q πQ I
  rw [hF]
  refine (indMap_hom_mk Q.subtype ((resFunctor πQ).map I) 1 _).trans ?_
  exact congrArg
    (fun x => Representation.IndV.mk Q.subtype (res πQ (ind S.subtype (res πS A))).ρ 1 x)
    ((resMap_hom_apply πQ I _).trans h3)

/-- The inverse of `TauCeti.Rep.harishChandraIndCompIso` sends `⟦g ⊗ₜ a⟧` to `⟦g ⊗ₜ ⟦1 ⊗ₜ a⟧⟧`. -/
@[simp↓]
theorem harishChandraIndCompIso_inv_app_hom_apply_mk (A : Rep.{max w u v v'} k L) (g : G) (a : A) :
    ((harishChandraIndCompIso.{w} k H hQ).inv.app A).hom
        (Representation.IndV.mk P.subtype (res π A).ρ g a) =
      Representation.IndV.mk Q.subtype (res πQ (ind S.subtype (res πS A))).ρ g
        (Representation.IndV.mk S.subtype (res πS A).ρ 1 a) := by
  refine (ind_hom_apply_mk P.subtype (B := res π A)
    ((harishChandraIndCompIso.{w} k H hQ).inv.app A) g a).trans ?_
  refine (congrArg (fun x => (ind Q.subtype (res πQ (ind S.subtype (res πS A)))).ρ g⁻¹ x)
    (harishChandraIndCompIso_inv_app_hom_apply_mk_one.{w} k H hQ A a)).trans ?_
  refine (Representation.ind_mk Q.subtype (res πQ (ind S.subtype (res πS A))).ρ g⁻¹ 1 _).trans ?_
  rw [inv_inv, one_mul]

/-- The isomorphism `TauCeti.Rep.harishChandraIndCompIso` sends `⟦g ⊗ₜ ⟦πQ q ⊗ₜ a⟧⟧` to
`⟦q * g ⊗ₜ a⟧`. As `πQ` is surjective, this determines it. -/
@[simp↓]
theorem harishChandraIndCompIso_hom_app_hom_apply_mk_mk (A : Rep.{max w u v v'} k L) (g : G)
    (q : Q) (a : A) :
    ((harishChandraIndCompIso.{w} k H hQ).hom.app A).hom
        (Representation.IndV.mk Q.subtype (res πQ (ind S.subtype (res πS A))).ρ g
          (Representation.IndV.mk S.subtype (res πS A).ρ (πQ q) a)) =
      Representation.IndV.mk P.subtype (res π A).ρ (q * g) a := by
  let F := (harishChandraIndCompIso.{w} k H hQ).hom.app A
  let mkQ := Representation.IndV.mk Q.subtype (res πQ (ind S.subtype (res πS A))).ρ
  let mkS := Representation.IndV.mk S.subtype (res πS A).ρ
  -- Move the inner coordinate `πQ q` to the outer one, where the formula for the inverse applies.
  have hS : (res πQ (ind S.subtype (res πS A))).ρ q⁻¹ (mkS 1 a) = mkS (πQ q) a := by
    refine (Representation.ind_mk S.subtype (res πS A).ρ (πQ q⁻¹) 1 a).trans ?_
    rw [map_inv, inv_inv, one_mul]
  have hmk : mkQ g (mkS (πQ q) a) = mkQ (q * g) (mkS 1 a) :=
    (congrArg (fun x => mkQ g x) hS).symm.trans
      (indV_mk_apply_inv Q.subtype (res πQ (ind S.subtype (res πS A))).ρ q g (mkS 1 a))
  refine (congrArg (fun x => F.hom x) (hmk.trans
    (harishChandraIndCompIso_inv_app_hom_apply_mk.{w} k H hQ A (q * g) a).symm)).trans ?_
  exact hom_inv_apply _ _ ((harishChandraIndCompIso.{w} k H hQ).app A) _

/-- The isomorphism `TauCeti.Rep.harishChandraIndCompIso` sends `⟦g ⊗ₜ ⟦1 ⊗ₜ a⟧⟧` to `⟦g ⊗ₜ a⟧`.
These are the generators in the formula for the inverse,
`TauCeti.Rep.harishChandraIndCompIso_inv_app_hom_apply_mk`. -/
@[simp↓]
theorem harishChandraIndCompIso_hom_app_hom_apply_mk_mk_one (A : Rep.{max w u v v'} k L) (g : G)
    (a : A) :
    ((harishChandraIndCompIso.{w} k H hQ).hom.app A).hom
        (Representation.IndV.mk Q.subtype (res πQ (ind S.subtype (res πS A))).ρ g
          (Representation.IndV.mk S.subtype (res πS A).ρ 1 a)) =
      Representation.IndV.mk P.subtype (res π A).ρ g a := by
  have h := harishChandraIndCompIso_hom_app_hom_apply_mk_mk.{w} k H hQ A g 1 a
  rwa [map_one, Subgroup.coe_one, one_mul] at h

/-! ### Compatibility with the adjunctions -/

/-- **Transitivity is compatible with the adjunctions `R ⊣ *R`.** A morphism `f : R^G_{L⊂P}(A) ⟶ N`
corresponds under `Rep.harishChandraIndResAdjunction` for `P` to the morphism obtained from the
composite of `TauCeti.Rep.harishChandraIndCompIso` with `f` by the adjunctions for `Q` and for `S`,
followed by `TauCeti.Rep.harishChandraResCompIso`. -/
theorem harishChandraIndResAdjunction_homEquiv_comp_harishChandraResCompIso_hom_app
    {A : Rep.{max w u v v'} k L} {N : Rep.{max w u v v'} k G}
    (f : (harishChandraInd.{max w v'} k P π).obj A ⟶ N) :
    (harishChandraIndResAdjunction.{max w v} k S πS hS).homEquiv A _
          ((harishChandraIndResAdjunction.{max w v'} k Q πQ hQ).homEquiv _ N
            ((harishChandraIndCompIso.{w} k H hQ).hom.app A ≫ f)) ≫
        (harishChandraResCompIso.{w} k H hQ hS).hom.app N =
      (harishChandraIndResAdjunction.{max w v'} k P π (H.surjective hQ hS)).homEquiv A N f := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun a => Subtype.ext ?_))
  refine Eq.trans ?_ (coe_harishChandraIndResAdjunction_homEquiv_apply_hom_apply.{max w v'}
    k P π (H.surjective hQ hS) f a).symm
  refine (coe_harishChandraResCompIso_hom_app_hom_apply.{w} k H hQ hS N _).trans ?_
  refine (congrArg Subtype.val (coe_harishChandraIndResAdjunction_homEquiv_apply_hom_apply.{max w v}
    k S πS hS _ a)).trans ?_
  refine (coe_harishChandraIndResAdjunction_homEquiv_apply_hom_apply.{max w v'}
    k Q πQ hQ _ _).trans ?_
  refine (Rep.comp_apply ((harishChandraIndCompIso.{w} k H hQ).hom.app A) f _).trans ?_
  exact congrArg (fun x => f.hom x)
    (harishChandraIndCompIso_hom_app_hom_apply_mk_mk_one.{w} k H hQ A 1 a)

/-- The formula `TauCeti.Rep.retract_harishChandraIndCompIso_hom_app_hom_apply` on generators. -/
private theorem retract_harishChandraIndCompIso_hom_app_hom_apply_mk_mk
    (A : Rep.{max w u v v'} k L) (g : G) (q : Q) (a : A) :
    Representation.IndV.retract P.subtype_injective (res π A).ρ
        (((harishChandraIndCompIso.{w} k H hQ).hom.app A).hom
          (Representation.IndV.mk Q.subtype (res πQ (ind S.subtype (res πS A))).ρ g
            (Representation.IndV.mk S.subtype (res πS A).ρ (πQ q) a))) =
      Representation.IndV.retract S.subtype_injective (res πS A).ρ
        (Representation.IndV.retract Q.subtype_injective (res πQ (ind S.subtype (res πS A))).ρ
          (Representation.IndV.mk Q.subtype (res πQ (ind S.subtype (res πS A))).ρ g
            (Representation.IndV.mk S.subtype (res πS A).ρ (πQ q) a))) := by
  let rP := Representation.IndV.retract P.subtype_injective (res π A).ρ
  let rS := Representation.IndV.retract S.subtype_injective (res πS A).ρ
  refine (congrArg (fun x => rP x)
    (harishChandraIndCompIso_hom_app_hom_apply_mk_mk.{w} k H hQ A g q a)).trans ?_
  by_cases hg : g ∈ Q
  · have hQg := Representation.IndV.retract_mk Q.subtype_injective
      (res πQ (ind S.subtype (res πS A))).ρ ⟨g, hg⟩
      (Representation.IndV.mk S.subtype (res πS A).ρ (πQ q) a)
    have hSg := (Representation.ind_mk S.subtype (res πS A).ρ (πQ ⟨g, hg⟩⁻¹) (πQ q) a).trans
      (congrArg (fun m => Representation.IndV.mk S.subtype (res πS A).ρ m a)
        (by simp : πQ q * (πQ ⟨g, hg⟩⁻¹)⁻¹ = πQ (q * ⟨g, hg⟩)))
    refine Eq.trans ?_ (congrArg (fun x => rS x) (hQg.trans hSg)).symm
    by_cases hS' : πQ (q * ⟨g, hg⟩) ∈ S
    · have hP : (q : G) * g ∈ P := (H.coe_mem_iff (q * ⟨g, hg⟩)).2 hS'
      refine (Representation.IndV.retract_mk P.subtype_injective (res π A).ρ ⟨_, hP⟩ a).trans
        (Eq.trans ?_ (Representation.IndV.retract_mk S.subtype_injective (res πS A).ρ
          ⟨_, hS'⟩ a).symm)
      refine congrArg (fun l => A.ρ l a) ?_
      exact (map_inv π _).trans <|
        (congrArg (·⁻¹) (H.apply_mk (q * ⟨g, hg⟩) hP hS')).trans (map_inv πS _).symm
    · have hP : (q : G) * g ∉ P := mt (H.coe_mem_iff (q * ⟨g, hg⟩)).1 hS'
      exact (Representation.IndV.retract_mk_of_notMem_range P.subtype_injective (res π A).ρ
        (by rwa [P.range_subtype]) a).trans
          (Representation.IndV.retract_mk_of_notMem_range S.subtype_injective (res πS A).ρ
            (by rwa [S.range_subtype]) a).symm
  · have hP : (q : G) * g ∉ P := fun h =>
      hg ((Subgroup.mul_mem_cancel_left Q q.property).1 (H.le h))
    refine (Representation.IndV.retract_mk_of_notMem_range P.subtype_injective (res π A).ρ
      (by rwa [P.range_subtype]) a).trans (Eq.trans ?_ (congrArg (fun x => rS x)
        (Representation.IndV.retract_mk_of_notMem_range Q.subtype_injective
          (res πQ (ind S.subtype (res πS A))).ρ (by rwa [Q.range_subtype]) _)).symm)
    exact (map_zero rS).symm

/-- The isomorphism `TauCeti.Rep.harishChandraIndCompIso` followed by the projection
`Representation.IndV.retract` of `R^G_{L⊂P}(A)` onto the summand of the trivial coset is the
composite of the projections for `Q` and for `S`. -/
@[simp↓]
theorem retract_harishChandraIndCompIso_hom_app_hom_apply (A : Rep.{max w u v v'} k L)
    (x : ind Q.subtype (res πQ (ind S.subtype (res πS A)))) :
    Representation.IndV.retract P.subtype_injective (res π A).ρ
        (((harishChandraIndCompIso.{w} k H hQ).hom.app A).hom x) =
      Representation.IndV.retract S.subtype_injective (res πS A).ρ
        (Representation.IndV.retract Q.subtype_injective
          (res πQ (ind S.subtype (res πS A))).ρ x) := by
  refine LinearMap.congr_fun
    (f := Representation.IndV.retract P.subtype_injective (res π A).ρ ∘ₗ
      ((harishChandraIndCompIso.{w} k H hQ).hom.app A).hom.toLinearMap)
    (g := Representation.IndV.retract S.subtype_injective (res πS A).ρ ∘ₗ
      Representation.IndV.retract Q.subtype_injective (res πQ (ind S.subtype (res πS A))).ρ) ?_ x
  refine Representation.IndV.hom_ext _ _ fun g => Representation.IndV.hom_ext _ _ fun m =>
    LinearMap.ext fun a => ?_
  obtain ⟨q, rfl⟩ := hQ m
  -- It remains to evaluate the composites of linear maps on `a`. `LinearMap.comp_apply` does not
  -- rewrite them, since their intermediate modules are the objects of the functors on one side and
  -- the induced modules on the other, which agree only by definition.
  exact retract_harishChandraIndCompIso_hom_app_hom_apply_mk_mk.{w} k H hQ A g q a

section Finite

variable [Q.FiniteIndex] [DecidableRel (QuotientGroup.rightRel Q)]
  [S.FiniteIndex] [DecidableRel (QuotientGroup.rightRel S)]
  [P.FiniteIndex] [DecidableRel (QuotientGroup.rightRel P)]

variable [Fintype πQ.ker] [Invertible (Fintype.card πQ.ker : k)]
  [Fintype πS.ker] [Invertible (Fintype.card πS.ker : k)]
  [Fintype π.ker] [Invertible (Fintype.card π.ker : k)]

/-- **Transitivity is compatible with the adjunctions `*R ⊣ R`.** Suppose that `P`, `Q` and `S` have
finite index and that the kernels of `π`, `πQ` and `πS` are finite of order invertible in `k`. A
morphism `f : N ⟶ R^G_{M⊂Q}(R^M_{L⊂S}(A))`, composed with `TauCeti.Rep.harishChandraIndCompIso`,
corresponds under `Rep.harishChandraResIndAdjunction` for `P` to the composite of the inverse of
`TauCeti.Rep.harishChandraResCompIso` with the morphism obtained from `f` by the adjunctions for `Q`
and for `S`. -/
theorem harishChandraResIndAdjunction_homEquiv_symm_comp_harishChandraIndCompIso_hom_app
    {A : Rep.{max w u v v'} k L} {N : Rep.{max w u v v'} k G}
    (f : N ⟶ (harishChandraInd.{max w v'} k Q πQ).obj ((harishChandraInd.{max w v} k S πS).obj A)) :
    ((harishChandraResIndAdjunction.{max w v'} k P π (H.surjective hQ hS)).homEquiv N A).symm
        (f ≫ (harishChandraIndCompIso.{w} k H hQ).hom.app A) =
      (harishChandraResCompIso.{w} k H hQ hS).inv.app N ≫
        ((harishChandraResIndAdjunction.{max w v} k S πS hS).homEquiv _ A).symm
          (((harishChandraResIndAdjunction.{max w v'} k Q πQ hQ).homEquiv N _).symm f) := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
  rw [Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  let rP := Representation.IndV.retract P.subtype_injective (res π A).ρ
  let y : Representation.invariants ((res S.subtype
      ((harishChandraRes.{max w v'} k Q πQ hQ).obj N)).ρ.comp πS.ker.subtype) :=
    ((harishChandraResCompIso.{w} k H hQ hS).inv.app N).hom v
  refine (harishChandraResIndAdjunction_homEquiv_symm_apply_hom_apply.{max w v'} k P π
    (H.surjective hQ hS) (f ≫ (harishChandraIndCompIso.{w} k H hQ).hom.app A) v).trans ?_
  refine (congrArg (fun x => rP x)
    (Rep.comp_apply f ((harishChandraIndCompIso.{w} k H hQ).hom.app A) v.val)).trans ?_
  refine Eq.trans ?_ (Rep.comp_apply ((harishChandraResCompIso.{w} k H hQ hS).inv.app N) _ v).symm
  refine (retract_harishChandraIndCompIso_hom_app_hom_apply.{w} k H hQ A (f.hom v.val)).trans ?_
  refine Eq.trans ?_ (harishChandraResIndAdjunction_homEquiv_symm_apply_hom_apply.{max w v} k S πS
    hS (((harishChandraResIndAdjunction.{max w v'} k Q πQ hQ).homEquiv N _).symm f) y).symm
  refine congrArg (fun x => Representation.IndV.retract S.subtype_injective (res πS A).ρ x) ?_
  refine Eq.trans ?_ (harishChandraResIndAdjunction_homEquiv_symm_apply_hom_apply.{max w v'} k Q πQ
    hQ f y.val).symm
  exact congrArg (fun n => Representation.IndV.retract Q.subtype_injective
    (res πQ (ind S.subtype (res πS A))).ρ (f.hom n))
      (coe_harishChandraResCompIso_inv_app_hom_apply.{w} k H hQ hS N v).symm

end Finite

end TauCeti.Rep
