/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.Subrepresentation.Quotient
public import TauCeti.RingTheory.SimpleModule.Socle

/-!
# The socle and the socle filtration of a representation

The **socle** `Representation.socle ρ` of a representation `ρ` of a monoid `G` on `V` over a
commutative ring `k` is the subrepresentation carried by the socle `TauCeti.socle` of the
`k[G]`-module `ρ.asModule`: the sum of the irreducible subrepresentations of `ρ`. Over a field it
is the largest semisimple subrepresentation, and it is everything exactly when `ρ` is semisimple.

The socle is characteristic. If `ψ : G ≃* G'` and a linear equivalence `e : V ≃ W` carries each
`ρ g` to `σ (ψ g)`, then `e` carries the socle of `ρ` onto the socle of `σ`
(`Representation.map_socle_of_comp_eq`): such an `e` is semilinear for the isomorphism of group
algebras induced by `ψ`, and semilinear equivalences preserve socles. The two special cases are
that equivalent representations have corresponding socles (`Representation.Equiv.map_socle`) and
that restriction along an isomorphism of monoids does not change the socle
(`Representation.socle_comp`).

Iterating gives the **socle filtration** (ascending Loewy series)
`0 = soc⁰ ≤ soc¹ ≤ soc² ≤ ⋯` of `ρ`, whose stage `socⁿ⁺¹` is the inverse image of the socle of the
quotient representation `V ⧸ socⁿ` (`Representation.socleFiltration`). Its first stage is the socle,
each graded piece `socⁿ⁺¹ ⧸ socⁿ` is the socle of `V ⧸ socⁿ`, hence semisimple over a field
(`Representation.map_mkQ_socleFiltration_succ`), every stage is characteristic in the same sense
as the socle (`Representation.map_socleFiltration_of_comp_eq`), and when the `k[G]`-module of `ρ`
has finite length, for instance when `V` is finite-dimensional over a field, the filtration reaches
`V` after finitely many steps (`Representation.exists_socleFiltration_eq_top`).

These are the properties used to reduce statements about finite orbits of representations under
automorphisms of the group to the semisimple case: a characteristic subrepresentation has finite
orbit whenever the representation does.

## Main definitions

* `Representation.socle`: the socle of a representation.
* `Representation.socleFiltration`: the socle filtration of a representation.

## Main results

* `Representation.le_socle`, `Representation.socle_le`: the socle is the supremum of the
  irreducible subrepresentations.
* `Representation.le_socle_iff_isSemisimpleRepresentation`: over a field, a subrepresentation lies
  in the socle exactly when it is semisimple; in particular the socle is semisimple
  (`Representation.isSemisimpleRepresentation_socle`).
* `Representation.socle_eq_top_iff`: the socle is everything exactly for a semisimple
  representation.
* `Representation.socle_ne_bot`: a nonzero representation with Artinian `k[G]`-module has nonzero
  socle.
* `Representation.map_socle_of_comp_eq`: socles correspond under an equivalence intertwining `ρ`
  with `σ` up to an isomorphism of the acting monoids.
* `Representation.socleFiltration_one`: the first stage of the socle filtration is the socle.
* `Representation.map_mkQ_socleFiltration_succ`: the graded pieces of the socle filtration are the
  socles of the successive quotients.
* `Representation.map_socleFiltration_of_comp_eq`: the stages correspond in the same way as socles.
* `Representation.exists_socleFiltration_eq_top`: the socle filtration of a representation of
  finite length is finite.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), §8.7, which inducts on the socle filtration of a representation of a surface group.
-/

public section

open scoped MonoidAlgebra

namespace Representation

section CommRing

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- The **socle** of a representation: the subrepresentation carried by the socle of the
`k[G]`-module `ρ.asModule`, that is, the sum of the irreducible subrepresentations of `ρ`
(`Representation.le_socle`, `Representation.socle_le`). -/
noncomputable def socle : Subrepresentation ρ :=
  Subrepresentation.ofSubmodule' (TauCeti.socle k[G] ρ.asModule)

/-- The `k[G]`-submodule carried by the socle of `ρ` is the socle of `ρ.asModule`. -/
theorem asSubmodule_socle : (socle ρ).asSubmodule = TauCeti.socle k[G] ρ.asModule :=
  Subrepresentation.subrepresentationSubmoduleOrderIso.apply_symm_apply _

variable {ρ} in
/-- A vector lies in the socle of `ρ` exactly when, read in `ρ.asModule`, it lies in the socle of
that `k[G]`-module. -/
theorem mem_socle_iff {v : V} :
    v ∈ socle ρ ↔ ρ.asModuleEquiv.symm v ∈ TauCeti.socle k[G] ρ.asModule :=
  Iff.rfl

variable {ρ}

/-- Every irreducible subrepresentation, that is, every atom of the lattice of subrepresentations,
lies in the socle. -/
theorem le_socle {W : Subrepresentation ρ} (hW : IsAtom W) : W ≤ socle ρ := by
  rw [← Subrepresentation.subrepresentationSubmoduleOrderIso.le_iff_le]
  exact TauCeti.le_socle (Subrepresentation.isSimpleModule_asSubmodule_iff.mpr hW)

/-- A subrepresentation containing every irreducible subrepresentation contains the socle. -/
theorem socle_le {S : Subrepresentation ρ} (h : ∀ W : Subrepresentation ρ, IsAtom W → W ≤ S) :
    socle ρ ≤ S := by
  rw [← Subrepresentation.subrepresentationSubmoduleOrderIso.le_iff_le]
  refine TauCeti.socle_le fun m hm ↦ ?_
  rw [← Subrepresentation.subrepresentationSubmoduleOrderIso.apply_symm_apply m,
    Subrepresentation.subrepresentationSubmoduleOrderIso.le_iff_le]
  refine h _ ?_
  rw [← Subrepresentation.isSimpleModule_asSubmodule_iff]
  exact (Subrepresentation.subrepresentationSubmoduleOrderIso.apply_symm_apply m).symm ▸ hm

/-- A nonzero representation whose `k[G]`-module is Artinian, for instance a representation on an
Artinian `k`-module (`Representation.isArtinian_asModule`), has a nonzero socle: it has an
irreducible subrepresentation. -/
theorem socle_ne_bot [IsArtinian k[G] ρ.asModule] [Nontrivial V] : socle ρ ≠ ⊥ := by
  have : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
  obtain ⟨m, hm⟩ := IsAtomic.exists_atom (Submodule k[G] ρ.asModule)
  intro h
  have h' : TauCeti.socle k[G] ρ.asModule = ⊥ := by
    rw [← asSubmodule_socle, h]
    exact Subrepresentation.subrepresentationSubmoduleOrderIso.map_bot
  exact TauCeti.socle_ne_bot_iff_exists_isAtom.mpr ⟨m, hm⟩ h'

section Transport

variable {G' W : Type*} [Monoid G'] [AddCommGroup W] [Module k W] {σ : Representation k G' W}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- A linear equivalence carrying each `ρ g` to `σ (ψ g)` carries the action of `a : k[G]` to the
action of its image under the isomorphism of group algebras induced by `ψ`. -/
private theorem apply_asAlgebraHom_of_comp_eq (ψ : G ≃* G') (e : V ≃ₗ[k] W)
    (he : ∀ g, e ∘ₗ ρ g = σ (ψ g) ∘ₗ e) (a : k[G]) (v : V) :
    e (ρ.asAlgebraHom a v) = σ.asAlgebraHom (MonoidAlgebra.mapDomainRingEquiv k ψ a) (e v) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single g r => simpa using congrArg (r • ·) (LinearMap.congr_fun (he g) v)

variable (ρ σ) in
/-- A linear equivalence carrying each `ρ g` to `σ (ψ g)` is semilinear for the isomorphism of
group algebras induced by `ψ`. -/
private noncomputable def asModuleSemilinearEquiv (ψ : G ≃* G') (e : V ≃ₗ[k] W)
    (he : ∀ g, e ∘ₗ ρ g = σ (ψ g) ∘ₗ e) :
    ρ.asModule ≃ₛₗ[(MonoidAlgebra.mapDomainRingEquiv k ψ : k[G] →+* k[G'])] σ.asModule where
  toFun x := σ.asModuleEquiv.symm (e (ρ.asModuleEquiv x))
  invFun y := ρ.asModuleEquiv.symm (e.symm (σ.asModuleEquiv y))
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    apply σ.asModuleEquiv.injective
    rw [LinearEquiv.apply_symm_apply, asModuleEquiv_map_smul, asModuleEquiv_map_smul,
      LinearEquiv.apply_symm_apply]
    exact apply_asAlgebraHom_of_comp_eq ψ e he a (ρ.asModuleEquiv x)
  left_inv x := by simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  right_inv y := by simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

private theorem asModuleSemilinearEquiv_apply (ψ : G ≃* G') (e : V ≃ₗ[k] W)
    (he : ∀ g, e ∘ₗ ρ g = σ (ψ g) ∘ₗ e) (x : ρ.asModule) :
    asModuleSemilinearEquiv ρ σ ψ e he x = σ.asModuleEquiv.symm (e (ρ.asModuleEquiv x)) :=
  rfl

/-- **Socles correspond under twisted intertwiners.** If `ψ : G ≃* G'` and the linear equivalence
`e : V ≃ W` carries each `ρ g` to `σ (ψ g)`, then `e` carries the socle of `ρ` onto the socle of
`σ`. -/
theorem map_socle_of_comp_eq (ψ : G ≃* G') (e : V ≃ₗ[k] W) (he : ∀ g, e ∘ₗ ρ g = σ (ψ g) ∘ₗ e) :
    (socle ρ).toSubmodule.map e.toLinearMap = (socle σ).toSubmodule := by
  have h := LinearEquiv.map_socle (asModuleSemilinearEquiv ρ σ ψ e he)
  ext w
  rw [Submodule.mem_map, Subrepresentation.mem_toSubmodule, mem_socle_iff, ← h, Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨ρ.asModuleEquiv.symm v, hv, (asModuleSemilinearEquiv_apply ψ e he _).trans <|
      congrArg (σ.asModuleEquiv.symm ∘ e) (ρ.asModuleEquiv.apply_symm_apply v)⟩
  · rintro ⟨x, hx, hxw⟩
    refine ⟨ρ.asModuleEquiv x, ?_, σ.asModuleEquiv.symm.injective ?_⟩
    · rwa [Subrepresentation.mem_toSubmodule, mem_socle_iff, LinearEquiv.symm_apply_apply]
    · exact (asModuleSemilinearEquiv_apply ψ e he x).symm.trans hxw

/-- An equivalence of representations carries the socle onto the socle. -/
theorem Equiv.map_socle {τ : Representation k G W} (e : ρ.Equiv τ) :
    (socle ρ).toSubmodule.map e.toLinearMap = (socle τ).toSubmodule :=
  map_socle_of_comp_eq (MulEquiv.refl G) e.toLinearEquiv e.isIntertwining'

variable (ρ) in
/-- Restricting a representation along an isomorphism of monoids does not change its socle. -/
theorem socle_comp (ψ : G' ≃* G) :
    (socle (ρ.comp ψ.toMonoidHom)).toSubmodule = (socle ρ).toSubmodule := by
  simpa using map_socle_of_comp_eq (ρ := ρ.comp ψ.toMonoidHom) (σ := ρ) ψ (LinearEquiv.refl k V)
    fun g ↦ rfl

end Transport

section Filtration

variable (ρ) in
/-- The **socle filtration** (ascending Loewy series) of a representation: stage `0` is `⊥`, and
stage `n + 1` is the inverse image of the socle of the quotient of `ρ` by stage `n`. -/
noncomputable def socleFiltration : ℕ → Subrepresentation ρ
  | 0 => ⊥
  | n + 1 => (socle (socleFiltration n).quotient).comap (socleFiltration n).mkQ

variable (ρ) in
/-- Stage `0` of the socle filtration is `⊥`. -/
@[simp]
theorem socleFiltration_zero : socleFiltration ρ 0 = ⊥ := by
  rw [socleFiltration]

variable (ρ) in
/-- Stage `n + 1` of the socle filtration is the inverse image of the socle of the quotient of `ρ`
by stage `n`. -/
theorem socleFiltration_succ (n : ℕ) :
    socleFiltration ρ (n + 1) =
      (socle (socleFiltration ρ n).quotient).comap (socleFiltration ρ n).mkQ := by
  rw [socleFiltration]

/-- Each stage of the socle filtration lies in the next. -/
theorem socleFiltration_le_succ (n : ℕ) : socleFiltration ρ n ≤ socleFiltration ρ (n + 1) := by
  intro v hv
  rw [socleFiltration_succ, Subrepresentation.mem_comap, Subrepresentation.coe_mkQ,
    Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hv,
    ← Subrepresentation.mem_toSubmodule]
  exact zero_mem _

/-- The socle filtration is increasing. -/
theorem monotone_socleFiltration : Monotone (socleFiltration ρ) :=
  monotone_nat_of_le_succ socleFiltration_le_succ

/-- The first stage of the socle filtration is the socle. -/
theorem socleFiltration_one : socleFiltration ρ 1 = socle ρ := by
  have h := map_socle_of_comp_eq (ρ := ρ) (σ := (socleFiltration ρ 0).quotient) (MulEquiv.refl G)
    (Submodule.quotEquivOfEqBot (socleFiltration ρ 0).toSubmodule
      ((congrArg _ (socleFiltration_zero ρ)).trans Subrepresentation.toSubmodule_bot)).symm
    fun g ↦ LinearMap.ext fun v ↦ rfl
  ext v
  rw [Subrepresentation.mem_toSubmodule, socleFiltration_succ, Subrepresentation.mem_comap,
    ← Subrepresentation.mem_toSubmodule, ← h, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
    Subrepresentation.coe_mkQ, Submodule.mkQ_apply, Submodule.quotEquivOfEqBot_apply_mk]

/-- **The graded pieces of the socle filtration are socles**: stage `n + 1` maps onto the socle of
the quotient of `ρ` by stage `n`. Over a field these pieces are therefore semisimple
(`Representation.isSemisimpleRepresentation_socle`). -/
theorem map_mkQ_socleFiltration_succ (n : ℕ) :
    (socleFiltration ρ (n + 1)).toSubmodule.map (socleFiltration ρ n).toSubmodule.mkQ =
      (socle (socleFiltration ρ n).quotient).toSubmodule := by
  rw [socleFiltration_succ, Subrepresentation.toSubmodule_comap, Subrepresentation.toLinearMap_mkQ,
    Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _)]

variable {G' W : Type*} [Monoid G'] [AddCommGroup W] [Module k W] {σ : Representation k G' W}

/-- **The stages of the socle filtration correspond under twisted intertwiners**, as the socle does
(`Representation.map_socle_of_comp_eq`). -/
theorem map_socleFiltration_of_comp_eq (ψ : G ≃* G') (e : V ≃ₗ[k] W)
    (he : ∀ g, e ∘ₗ ρ g = σ (ψ g) ∘ₗ e) (n : ℕ) :
    (socleFiltration ρ n).toSubmodule.map e.toLinearMap = (socleFiltration σ n).toSubmodule := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e' := Submodule.Quotient.equiv _ _ e ih
    have h := map_socle_of_comp_eq (ρ := (socleFiltration ρ n).quotient)
      (σ := (socleFiltration σ n).quotient) ψ e' fun g ↦ by
        ext v
        simpa [e', Submodule.Quotient.equiv_apply] using congrArg Submodule.Quotient.mk
          (LinearMap.congr_fun (he g) v)
    have key (x) : x ∈ socle (socleFiltration σ n).quotient ↔
        e'.symm x ∈ socle (socleFiltration ρ n).quotient := by
      rw [← Subrepresentation.mem_toSubmodule, ← h, Submodule.mem_map_equiv,
        Subrepresentation.mem_toSubmodule]
    ext w
    simp only [Submodule.mem_map_equiv, Subrepresentation.mem_toSubmodule, socleFiltration_succ,
      Subrepresentation.mem_comap, key]
    simp [e']

/-- **The socle filtration of a representation of finite length is finite**: when the
`k[G]`-module of `ρ` is Artinian and Noetherian, for instance when `V` has finite length over `k`
(`Representation.isArtinian_asModule`, `Representation.isNoetherian_asModule`), the filtration
reaches the whole representation after finitely many steps. -/
theorem exists_socleFiltration_eq_top [IsArtinian k[G] ρ.asModule] [IsNoetherian k[G] ρ.asModule] :
    ∃ n, socleFiltration ρ n = ⊤ := by
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition
    ⟨fun n ↦ Subrepresentation.subrepresentationSubmoduleOrderIso (socleFiltration ρ n),
      fun _ _ h ↦ OrderIso.monotone _ (monotone_socleFiltration h)⟩
  refine ⟨n, by_contra fun hne ↦ ?_⟩
  have : Nontrivial (V ⧸ (socleFiltration ρ n).toSubmodule) :=
    Submodule.Quotient.nontrivial_iff.2 fun h ↦ hne
      (Subrepresentation.toSubmodule_injective (h.trans Subrepresentation.toSubmodule_top.symm))
  -- The quotient's `k[G]`-module is a quotient of that of `ρ`, so it is Artinian too.
  have : IsArtinian k[G] (socleFiltration ρ n).quotient.asModule :=
    isArtinian_of_surjective ρ.asModule
      (IntertwiningMap.equivLinearMapAsModule _ _ (socleFiltration ρ n).mkQ)
      (socleFiltration ρ n).mkQ_surjective
  refine socle_ne_bot (ρ := (socleFiltration ρ n).quotient) <|
    Subrepresentation.comap_injective_of_surjective (socleFiltration ρ n).mkQ_surjective ?_
  rw [Subrepresentation.comap_bot, Subrepresentation.ker_mkQ, ← socleFiltration_succ]
  exact Subrepresentation.subrepresentationSubmoduleOrderIso.injective (hn (n + 1) n.le_succ).symm

end Filtration

end CommRing

section Field

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- **Over a field, a subrepresentation lies in the socle exactly when it is semisimple**, so the
socle is the largest semisimple subrepresentation. -/
theorem le_socle_iff_isSemisimpleRepresentation {W : Subrepresentation ρ} :
    W ≤ socle ρ ↔ W.toRepresentation.IsSemisimpleRepresentation := by
  rw [← Subrepresentation.subrepresentationSubmoduleOrderIso.le_iff_le,
    isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  simp only [Subrepresentation.subrepresentationSubmoduleOrderIso_apply, asSubmodule_socle,
    TauCeti.le_socle_iff_isSemisimpleModule]
  exact ⟨fun _ ↦ .congr W.asModuleEquivAsSubmodule,
    fun _ ↦ .congr W.asModuleEquivAsSubmodule.symm⟩

/-- **The socle of a representation over a field is semisimple.** -/
instance isSemisimpleRepresentation_socle :
    (socle ρ).toRepresentation.IsSemisimpleRepresentation :=
  le_socle_iff_isSemisimpleRepresentation.mp le_rfl

/-- The socle is everything exactly for a semisimple representation. -/
theorem socle_eq_top_iff : socle ρ = ⊤ ↔ ρ.IsSemisimpleRepresentation := by
  rw [← (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).apply_eq_iff_eq,
    OrderIso.map_top, Subrepresentation.subrepresentationSubmoduleOrderIso_apply,
    asSubmodule_socle, TauCeti.socle_eq_top_iff,
    isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]

end Field

end Representation
