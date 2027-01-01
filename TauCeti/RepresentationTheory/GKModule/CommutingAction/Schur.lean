/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction
public import TauCeti.RepresentationTheory.GKModule.Schur
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Schur's lemma for a `(𝔤, K)`-module with a commuting group action

Let `M` be a `(𝔤, K)`-module over an algebraically closed field with a commuting action `A` of a
topological group `G` that has a compact open subgroup. In the theory of automorphic forms `G` is
the group of finite adelic points. If `M` is irreducible and admissible for the three actions
together, then every endomorphism of `M` commuting with all three is a scalar.

The `(𝔤, K)`-module `M` alone is in general neither irreducible nor admissible, so this does not
follow from Schur's lemma for `(𝔤, K)`-modules. However, every vector is fixed by a compact open
subgroup `J` of `G`, and the `J`-fixed vectors form an admissible `(𝔤, K)`-module. An endomorphism
has an eigenvector there, and its eigenspace in `M` is stable under the three actions.

Four consequences are drawn here. The centre of `G` acts by scalars. Central elements of `𝔤` fixed
by `K` act by scalars, and so do the elements of `K` that act trivially on `𝔤` and whose operators
commute with those of `K`. For automorphic forms this gives the values of central characters at the
archimedean places. The centre of the enveloping algebra acts by scalars if it commutes with `K`, so
`M` has an infinitesimal character. If `𝔤`, `K` and `G` are all commutative and `K` acts trivially
on `𝔤`, as for a torus, then `M` is a line.

## Main statements

* `TauCeti.GKModule.CommutingAction.IsIrreducible.exists_forall_apply_eq_smul`: **Schur's lemma**
  for the joint action.
* `exists_forall_ρ_apply_eq_smul_of_mem_center`, in the namespace
  `TauCeti.GKModule.CommutingAction.IsIrreducible`: the centre of `G` acts by scalars.
* `TauCeti.GKModule.CommutingAction.IsIrreducible.exists_forall_lie_eq_smul` and
  `TauCeti.GKModule.CommutingAction.IsIrreducible.exists_forall_gkModule_ρ_apply_eq_smul`: central
  elements of `𝔤` fixed by `K`, and central elements of `K` acting trivially on `𝔤`, act by scalars.
* `TauCeti.GKModule.CommutingAction.IsIrreducible.exists_hasInfinitesimalCharacter`: an irreducible
  admissible module for the joint action has an infinitesimal character.
* `TauCeti.GKModule.CommutingAction.IsIrreducible.finrank_eq_one` and
  `TauCeti.GKModule.CommutingAction.IsAdmissible.isIrreducible_iff_finrank_eq_one`: in the
  commutative case the irreducible admissible modules are the lines.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic Forms,
  Representations and L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), 179–183, for
  irreducible admissible modules of the adelic group.
-/

public section

namespace TauCeti.GKModule.CommutingAction

open Representation _root_.TauCeti.UniversalEnvelopingAlgebra

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {M : GKModule Ad V}

variable [IsAlgClosed k] {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {A : CommutingAction M G}

/-- **Schur's lemma for the joint action.** Let `G` have a compact open subgroup and let `k` be
algebraically closed. An endomorphism of a `(𝔤, K)`-module that commutes with an action of `G` is a
scalar, if the module is irreducible and admissible for the joint action of `𝔤`, `K` and `G`. -/
theorem IsIrreducible.exists_forall_apply_eq_smul (hA : A.IsIrreducible) (hadm : A.IsAdmissible)
    (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G)) (f : M.Hom M)
    (hf : A.ρ.IsIntertwiningMap A.ρ f.toLieModuleHom.toLinearMap) :
    ∃ c : k, ∀ v, f v = c • v := by
  have := hA.nontrivial
  have := hadm.isSmooth
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  -- A compact open subgroup `J` fixes `v`, and `f` has an eigenvector among the `J`-fixed vectors.
  obtain ⟨J₀, hJ₀⟩ := hG
  obtain ⟨J, ⟨hJ, -⟩, hJv⟩ := OpenSubgroup.isCoinitial_isCompact_and_le hJ₀
    ⟨A.ρ.stabilizer v, IsSmooth.isOpen_stabilizer v⟩
  have hvJ : v ∈ A.invariants J.toSubgroup := A.mem_invariants.mpr fun g ↦
    mem_stabilizer.mp (hJv g.property)
  have : Nontrivial (A.invariants J.toSubgroup).toLieSubmodule :=
    ⟨⟨v, hvJ⟩, 0, fun h ↦ hv (congrArg Subtype.val h)⟩
  obtain ⟨c, w, hw, hfw⟩ := exists_ne_zero_apply_eq_smul
    (hadm.hasFiniteMultiplicities_invariants J hJ) (invariantsMap f hf J.toSubgroup)
  have hfw' : f w = c • (w : V) := by
    rw [← invariantsMap_apply_coe f hf, hfw, LieSubmodule.coe_smul]
  have h : f.eigenspace c = ⊤ := hA.eq_top _ (hf.isStable_eigenspace c) fun h ↦
    hw (Subtype.ext (GKSubmodule.mem_bot.mp (h ▸ Hom.mem_eigenspace.mpr hfw')))
  exact ⟨c, fun v ↦ Hom.mem_eigenspace.mp (h ▸ GKSubmodule.mem_top v)⟩

/-- An operator of a second commuting action that also commutes with `G` is a scalar, if the module
is irreducible and admissible for the joint action of `𝔤`, `K` and `G`. -/
theorem IsIrreducible.exists_forall_ρ_apply_eq_smul (hA : A.IsIrreducible) (hadm : A.IsAdmissible)
    (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G)) {H : Type*} [Monoid H]
    (C : CommutingAction M H) {h : H} (hC : ∀ g, Commute (C.ρ h) (A.ρ g)) :
    ∃ c : k, ∀ v, C.ρ h v = c • v := by
  simpa using hA.exists_forall_apply_eq_smul hadm hG (C.toHom h) (isIntertwiningMap_toHom C hC)

/-- **The centre of `G` acts by scalars** on an irreducible admissible module. -/
theorem IsIrreducible.exists_forall_ρ_apply_eq_smul_of_mem_center (hA : A.IsIrreducible)
    (hadm : A.IsAdmissible) (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G)) {z : G}
    (hz : z ∈ Subgroup.center G) : ∃ c : k, ∀ v, A.ρ z v = c • v :=
  hA.exists_forall_ρ_apply_eq_smul hadm hG A fun g ↦
    ((commute_iff_eq z g).2 (Subgroup.mem_center_iff.1 hz g).symm).map A.ρ

/-- **A central element of the Lie algebra that is fixed by `K` acts by a scalar**, if the module is
irreducible and admissible for the joint action of `𝔤`, `K` and `G`. -/
theorem IsIrreducible.exists_forall_lie_eq_smul (hA : A.IsIrreducible) (hadm : A.IsAdmissible)
    (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G)) {x : 𝔤} (hx : ∀ y : 𝔤, ⁅x, y⁆ = 0)
    (hK : ∀ a, Ad a x = x) : ∃ c : k, ∀ v : V, ⁅x, v⁆ = c • v := by
  simpa using hA.exists_forall_apply_eq_smul hadm hG
    { toLinearMap := LieModule.toEnd k 𝔤 V x
      map_lie' {y v} := by simp [leibniz_lie x y v, hx]
      map_ρ a v := by simp [M.map_lie, hK] }
    ⟨fun g v ↦ by simp [A.map_lie]⟩

/-- **An element of `K` that acts trivially on `𝔤` and whose operator commutes with those of `K`
acts by a scalar**, if the module is irreducible and admissible for the joint action of `𝔤`, `K` and
`G`. -/
theorem IsIrreducible.exists_forall_gkModule_ρ_apply_eq_smul (hA : A.IsIrreducible)
    (hadm : A.IsAdmissible) (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G)) {a : K}
    (ha : ∀ x, Ad a x = x) (hK : ∀ b, Commute (M.ρ a) (M.ρ b)) :
    ∃ c : k, ∀ v : V, M.ρ a v = c • v := by
  simpa using hA.exists_forall_apply_eq_smul hadm hG
    { toLinearMap := M.ρ a
      map_lie' {x v} := by simp [M.map_lie, ha]
      map_ρ b v := by simpa using LinearMap.congr_fun (hK b).eq v }
    ⟨fun g v ↦ by simp [A.map_ρ]⟩

/-- **An irreducible admissible module for the joint action has an infinitesimal character** when
the centre of `U(𝔤)` commutes with `K`, as it does when `Ad(K)` fixes that centre
(`TauCeti.GKModule.map_centralAction_of_map_eq`). -/
theorem IsIrreducible.exists_hasInfinitesimalCharacter (hA : A.IsIrreducible)
    (hadm : A.IsAdmissible) (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G))
    (hZ : ∀ (a : K) (z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)) (v : V),
      M.ρ a (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ a v)) :
    ∃ χ : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) →ₐ[k] k,
      HasInfinitesimalCharacter k 𝔤 V χ := by
  refine exists_hasInfinitesimalCharacter_iff.2 fun z ↦ ?_
  simpa only [Hom.coe_mk, LieModuleHom.coe_mk] using hA.exists_forall_apply_eq_smul hadm hG
    ⟨{ centralAction k 𝔤 V z with map_lie' := centralAction_lie z _ _ }, fun a v ↦ by
      simpa only [LieModuleHom.coe_mk] using (hZ a z v).symm⟩
    -- `G` commutes with `𝔤`, hence with the centre of `U(𝔤)`.
    ⟨fun g v ↦ by
      simpa only [LieModuleHom.coe_toLinearMap, LieModuleHom.coe_mk, Hom.coe_toLieModuleHom,
        toHom_apply] using (map_centralAction (A.toHom g).toLieModuleHom z v).symm⟩

/-- **An irreducible admissible module for commutative `𝔤`, `K` and `G` is a line**, if `K` acts
trivially on `𝔤`. This is the case of a torus, where such a module is a character. -/
theorem IsIrreducible.finrank_eq_one [IsLieAbelian 𝔤] [IsMulCommutative K] [Ad.IsTrivial]
    [IsMulCommutative G] (hA : A.IsIrreducible) (hadm : A.IsAdmissible)
    (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G)) : Module.finrank k V = 1 := by
  have h𝔤 (x : 𝔤) : ∃ c : k, ∀ v : V, ⁅x, v⁆ = c • v :=
    hA.exists_forall_lie_eq_smul hadm hG (trivial_lie_zero 𝔤 𝔤 x) fun a ↦ by simp [isTrivial_apply]
  have hK (a : K) : ∃ c : k, ∀ v : V, M.ρ a v = c • v :=
    hA.exists_forall_gkModule_ρ_apply_eq_smul hadm hG (fun x ↦ by simp [isTrivial_apply])
      fun b ↦ ((commute_iff_eq a b).mpr (mul_comm' a b)).map M.ρ
  have hG' (g : G) : ∃ c : k, ∀ v : V, A.ρ g v = c • v :=
    hA.exists_forall_ρ_apply_eq_smul hadm hG A fun h ↦
      ((commute_iff_eq g h).mpr (mul_comm' g h)).map A.ρ
  have := hA.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  -- All three actions are by scalars, so the line of `v` is stable.
  have hmem {c : k} {w w' : V} (h : w' = c • w) (hw : w ∈ k ∙ v) : w' ∈ k ∙ v :=
    h ▸ Submodule.smul_mem _ c hw
  let L : GKSubmodule M :=
    { toLieSubmodule :=
        { toSubmodule := k ∙ v
          lie_mem {x w} hw := hmem ((h𝔤 x).choose_spec w) hw }
      apply_mem a w hw := hmem ((hK a).choose_spec w) hw }
  have hL_mem {w : V} : w ∈ L ↔ w ∈ k ∙ v :=
    GKSubmodule.mem_toLieSubmodule.symm.trans (LieSubmodule.mem_mk_iff' _ _)
  have hL : L = ⊤ := hA.eq_top L
    (A.isStable_iff.mpr fun g w hw ↦
      hL_mem.mpr (hmem ((hG' g).choose_spec w) (hL_mem.mp hw)))
    fun h ↦ hv (GKSubmodule.mem_bot.mp (h ▸ hL_mem.mpr (Submodule.mem_span_singleton_self v)))
  refine _root_.finrank_eq_one v hv fun w ↦ Submodule.mem_span_singleton.mp ?_
  exact hL_mem.mp (hL ▸ GKSubmodule.mem_top w)

/-- For commutative `𝔤`, `K` and `G`, with `K` acting trivially on `𝔤`, an admissible module is
irreducible for the joint action exactly when it is a line. -/
theorem IsAdmissible.isIrreducible_iff_finrank_eq_one [IsLieAbelian 𝔤] [IsMulCommutative K]
    [Ad.IsTrivial] [IsMulCommutative G] (hadm : A.IsAdmissible)
    (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G)) :
    A.IsIrreducible ↔ Module.finrank k V = 1 :=
  ⟨fun hA ↦ hA.finrank_eq_one hadm hG, fun h ↦ A.isIrreducible (isIrreducible_of_finrank_eq_one h)⟩

end TauCeti.GKModule.CommutingAction
