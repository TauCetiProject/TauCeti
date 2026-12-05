/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coefficients.PointwiseHom
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
public import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SplittingTorsor.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Graded.Comm
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Unit

/-!
# The connecting map is the cup product with the splitting class

Let `0 → A → B → C → 0` be a short exact sequence of discrete `G`-modules over a compact group, and
suppose that it splits additively. An additive section `s : C → B` defines the splitting cocycle
`γ(g) = g • s -ᵥ s` with values in `Hom_pt(C, A)`, the additive maps `C → A` with the topology of
pointwise convergence (`TauCeti.ContCohomology.DiscreteShortExact.splittingCocycle`). This file
proves that in every degree `m` the connecting map `δ : Hᵐ(G, C) → Hᵐ⁺¹(G, A)` of continuous
cohomology is the cup product with the class of `γ`, formed with the evaluation pairing
`Hom_pt(C, A) × C → A`:

```text
δ x = [γ] ⌣ x.
```

No finiteness is assumed on `C`. The degree-zero case is
`TauCeti.ContCohomology.DiscreteShortExact.explicitDelta0_eq_explicitCup10_splittingClass`.

The class of `γ` lives on the canonical carrier: it is the class
`TauCeti.ContCohomology.DiscreteShortExact.canonicalSplittingClass` in
`continuousCohomology 1 (TauCeti.PointwiseHom.topRep G C A)` of the homogeneous cochain
`(g₀, g₁) ↦ g₁ • s -ᵥ g₀ • s`, whose value at `g₀ = 1` is `γ(g₁)`; it does not depend on `s`.

The proof lifts a cocycle `c` on `C` to the cochain `c ⌣ σ` on `B`, where `σ` is the homogeneous
`0`-cochain `g ↦ g • s` with values in `Hom_pt(C, B)` and the cup product is formed with evaluation:
it lifts `c` because `s` is a section, and its differential is `(-1)ᵐ c ⌣ dσ` by the Leibniz rule,
where `dσ` is the image of the splitting cochain. This identifies `δ [c]` with
`(-1)ᵐ [c] ⌣ [γ]`, and graded commutativity of the cup product moves `[γ]` to the left.

## Main definitions

* `TauCeti.ContCohomology.DiscreteShortExact.splittingCochain`: the homogeneous splitting cochain
  of an additive section.
* `TauCeti.ContCohomology.DiscreteShortExact.canonicalSplittingClass`: its class in
  `H¹(G, Hom_pt(C, A))`.

## Main statements

* `TauCeti.ContCohomology.DiscreteShortExact.canonicalSplittingClass_eq`: the class is that of the
  splitting cochain of any additive section.
* `TauCeti.ContCohomology.DiscreteShortExact.delta_eq_cup_canonicalSplittingClass`:
  `δ x = [γ] ⌣ x` in every degree.

## References

* Y. Harpaz, O. Wittenberg, *The Massey vanishing conjecture for number fields*, §5, Lemma 5.5.
  The source states the formula with the discrete topology on `Hom(C, A)`, which is correct for
  finitely generated `C`.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace ContCohomology.DiscreteShortExact

open _root_.ContinuousCohomology TauCeti.ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type u} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  {C : Type u} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  [ContinuousSMul G C]
  (S : DiscreteShortExact G A B C)

/-- The homogeneous form `(g₀, g₁) ↦ g₁ • s -ᵥ g₀ • s` of the splitting cocycle of `s`, as a
homogeneous `1`-cochain with values in `Hom_pt(C, A)`. -/
noncomputable def splittingCochain (s : S.AddSection) :
    (TopRep.homogeneousCochains (PointwiseHom.topRep G C A)).X 1 :=
  ⟨ContinuousMap.curry ⟨fun p : G × G => (p.2 • s -ᵥ p.1 • s : PointwiseHom G C A), by
      have : Nonempty S.AddSection := ⟨s⟩
      -- `g₁ • s -ᵥ g₀ • s = γ(g₁) - γ(g₀)` for the splitting cocycle `γ`, which is continuous
      have h : (fun p : G × G => (p.2 • s -ᵥ p.1 • s : PointwiseHom G C A)) =
          fun p => S.splittingCocycle s p.2 - S.splittingCocycle s p.1 :=
        funext fun p => by
          rw [splittingCocycle_apply, splittingCocycle_apply, vsub_sub_vsub_cancel_right]
      rw [h]
      exact ((S.continuous_splittingCocycle s).comp continuous_snd).sub
        ((S.continuous_splittingCocycle s).comp continuous_fst)⟩, fun g => by
    ext h k
    -- the operator of `g` on the coefficients is the conjugation action, by definition
    change g • ((g⁻¹ * k) • s -ᵥ (g⁻¹ * h) • s) = k • s -ᵥ h • s
    rw [← AddSection.smul_vsub, smul_smul, smul_smul, mul_inv_cancel_left, mul_inv_cancel_left]⟩

/-- The homogeneous splitting cochain takes the value `g₁ • s -ᵥ g₀ • s` at `(g₀, g₁)`. -/
@[simp]
theorem splittingCochain_apply (s : S.AddSection) (g₀ g₁ : G) :
    (S.splittingCochain s).val g₀ g₁ = (g₁ • s -ᵥ g₀ • s : PointwiseHom G C A) := (rfl)

/-- At `g₀ = 1` the homogeneous splitting cochain is the splitting cocycle. -/
theorem splittingCochain_one_apply (s : S.AddSection) (g : G) :
    (S.splittingCochain s).val 1 g = S.splittingCocycle s g := by
  rw [splittingCochain_apply, one_smul, splittingCocycle_apply]

/-- The homogeneous splitting cochain is a cocycle. -/
theorem d_splittingCochain (s : S.AddSection) :
    ((TopRep.homogeneousCochains (PointwiseHom.topRep G C A)).d 1 2).hom
      (S.splittingCochain s) = 0 := by
  have : Nonempty S.AddSection := ⟨s⟩
  apply Subtype.ext
  rw [TopRep.homogeneousCochains.d_apply]
  ext g h k : 3
  simp only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom, sub_apply,
    ContRepresentation.coind₁ι_toFun, ContRepresentation.coind₁Map_toFun,
    ContinuousMap.sub_apply, ContinuousMap.const_apply, ContinuousMap.comp_apply,
    ContinuousLinearMap.coe_toContinuousMap, ContIntertwiningMap.toContinuousLinearMap_sub,
    ContIntertwiningMap.toContinuousLinearMap_apply, ZeroMemClass.coe_zero,
    ContinuousMap.zero_apply]
  rw [splittingCochain_apply, splittingCochain_apply, splittingCochain_apply]
  -- the subtraction above is that of the carrier of the coefficients, which is `Hom_pt(C, A)`
  exact (congrArg _ (vsub_sub_vsub_cancel_right _ _ _)).trans (sub_self _)

/-- In the presence of an additive section `s`, the orbit maps `g ↦ g • u` of `Hom_pt(C, A)` are
continuous: `g • u - u = γ_{u +ᵥ s}(g) - γ_s(g)` is a difference of splitting cocycles. -/
private theorem continuous_topRep_ρ_apply_of_addSection (s : S.AddSection)
    (u : PointwiseHom G C A) : Continuous fun g => (PointwiseHom.topRep G C A).ρ g u := by
  have h : (fun g : G => g • u) =
      fun g => S.splittingCocycle (u +ᵥ s) g - S.splittingCocycle s g + u := funext fun g => by
    rw [S.splittingCocycle_vadd, Pi.add_apply, d0_apply]
    abel
  exact (h ▸ (((S.continuous_splittingCocycle _).sub (S.continuous_splittingCocycle s)).add
    continuous_const) : Continuous fun g : G => g • u)

/-- Translating the section by `u` changes its homogeneous splitting cochain by the differential
of the homogeneous `0`-cochain `g ↦ g • u`. -/
private theorem splittingCochain_vadd_sub (u : PointwiseHom G C A) (s : S.AddSection) :
    S.splittingCochain (u +ᵥ s) - S.splittingCochain s =
      ((TopRep.homogeneousCochains (PointwiseHom.topRep G C A)).d 0 1).hom
        (orbitCochain (PointwiseHom.topRep G C A) u
          (S.continuous_topRep_ρ_apply_of_addSection s u)) := by
  have : Nonempty S.AddSection := ⟨s⟩
  apply Subtype.ext
  ext g₀ g₁ : 2
  refine (?_ : _ = _).trans (d_orbitCochain_apply _ _ _ g₀ g₁).symm
  rw [Submodule.coe_sub, ContinuousMap.sub_apply, ContinuousMap.sub_apply, splittingCochain_apply,
    splittingCochain_apply]
  -- the subtraction above is that of the carrier of the coefficients, which is `Hom_pt(C, A)`
  have key : (g₁ • (u +ᵥ s) -ᵥ g₀ • (u +ᵥ s) : PointwiseHom G C A) - (g₁ • s -ᵥ g₀ • s) =
      g₁ • u - g₀ • u := by
    rw [AddSection.smul_vadd, AddSection.smul_vadd, vadd_vsub_vadd_comm, add_sub_cancel_right]
  exact key

/-- **The splitting class in continuous cohomology** `[γ] ∈ H¹(G, Hom_pt(C, A))`: the class of
the homogeneous splitting cochain `(g₀, g₁) ↦ g₁ • s -ᵥ g₀ • s` of an additive section `s`, which
does not depend on `s` (`TauCeti.ContCohomology.DiscreteShortExact.canonicalSplittingClass_eq`).
Its representative at `g₀ = 1` is the splitting cocycle
`TauCeti.ContCohomology.DiscreteShortExact.splittingCocycle`. -/
noncomputable def canonicalSplittingClass [Nonempty S.AddSection] :
    continuousCohomology 1 (PointwiseHom.topRep G C A) :=
  (PointwiseHom.topRep G C A).cochainClass 1 (S.splittingCochain (Classical.arbitrary _))
    (S.d_splittingCochain _)

/-- The splitting class is the class of the homogeneous splitting cochain of any additive
section. -/
theorem canonicalSplittingClass_eq [Nonempty S.AddSection] (s : S.AddSection) :
    S.canonicalSplittingClass = (PointwiseHom.topRep G C A).cochainClass 1 (S.splittingCochain s)
      (S.d_splittingCochain s) := by
  have h := S.splittingCochain_vadd_sub (Classical.arbitrary S.AddSection -ᵥ s) s
  rw [vsub_vadd] at h
  exact TopRep.cochainClass_eq_of_sub_eq_d rfl _ _ _ h

/-- The section `s` as the homogeneous `0`-cochain `g ↦ g • s` with values in `Hom_pt(C, B)`. -/
private noncomputable def sectionCochain (s : S.AddSection) :
    (TopRep.homogeneousCochains (PointwiseHom.topRep G C B)).X 0 :=
  orbitCochain _ (PointwiseHom.of G s.toAddMonoidHom) (PointwiseHom.continuous_topRep_ρ_apply _)

omit [IsTopologicalGroup G] [ContinuousSMul G C] in
/-- Evaluation commutes with postcomposition by an equivariant map `f : N → N'`, in the form in
which the cup products below need it. -/
private theorem ofDiscreteModulePair_evalTopPairing_flip {N N' : Type u} [AddCommGroup N]
    [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N] [AddCommGroup N']
    [TopologicalSpace N'] [DiscreteTopology N'] [DistribMulAction G N'] (f : N →+ N')
    (hf : ∀ (g : G) (n : N), f (g • n) = g • f n) (x : C) (y : PointwiseHom G C N) :
    (ofDiscreteModulePair (ContinuousMonoidHom.id G : G →* G) f.toIntLinearMap hf).hom
        ((PointwiseHom.evalTopPairing G C N).flip.bil x y) =
      (PointwiseHom.evalTopPairing G C N').flip.bil x ((PointwiseHom.topRepMap f hf).hom y) :=
  ((ofDiscreteModulePair_hom_apply _ _ _ _).trans
    (congrArg f (TopPairing.flip_bil (PointwiseHom.evalTopPairing G C N) x y))).trans
    ((PointwiseHom.postcompCLM_apply f y x).symm.trans
      (TopPairing.flip_bil (PointwiseHom.evalTopPairing G C N') x
        ((PointwiseHom.topRepMap f hf).hom y)).symm)

/-- `a ⌣ σ` lifts `a`, because `s` is a section. -/
private theorem proj_cupCochain_sectionCochain (s : S.AddSection) (m : ℕ)
    (a : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C)).X m) :
    (S.continuousCochainsShortExact.g.f m).hom
      ((PointwiseHom.evalTopPairing G C B).flip.cupCochain m 0 a (S.sectionCochain s)) = a := by
  have hinv (g : G) : (PointwiseHom.topRep G C C).ρ g (PointwiseHom.of G (AddMonoidHom.id C)) =
      PointwiseHom.of G (AddMonoidHom.id C) :=
    (PointwiseHom.topRep_ρ_apply g _).trans (PointwiseHom.ext fun c' => by simp)
  have hw := PointwiseHom.continuous_topRep_ρ_apply (G := G) (M := C) (N := C)
    (PointwiseHom.of G (AddMonoidHom.id C))
  -- the image of `σ` in `Hom_pt(C, C)` is the constant cochain of the identity
  have hfv : (PointwiseHom.topRepMap S.proj S.proj_equivariant).hom
      (PointwiseHom.of G s.toAddMonoidHom) = PointwiseHom.of G (AddMonoidHom.id C) :=
    PointwiseHom.ext fun c' => (PointwiseHom.postcompCLM_apply _ _ c').trans (by simp)
  rw [S.continuousCochainsShortExact_g_f_apply]
  exact ((PointwiseHom.evalTopPairing G C B).flip.cupCochain_cochainsMap_left_id
    (PointwiseHom.evalTopPairing G C C).flip (PointwiseHom.topRepMap S.proj S.proj_equivariant)
    _ (ofDiscreteModulePair_evalTopPairing_flip (C := C) S.proj S.proj_equivariant) m 0 a _).trans
    ((congrArg (((PointwiseHom.evalTopPairing G C C).flip.cupCochain m 0) a)
      ((cochainsMap_orbitCochain _ _ hw hfv).trans
        (orbitCochain_eq_iCycles_degreeZeroCocycle _ _ hw hinv))).trans
      (TopPairing.cupCochain_degreeZeroCocycle_right _ _
        (fun x => (TopPairing.flip_bil _ _ _).trans (PointwiseHom.of_apply _ x)) hinv m _))

/-- The image of the splitting cochain in `Hom_pt(C, B)` is the differential of `σ`. -/
private theorem cochainsMap_incl_splittingCochain (s : S.AddSection) :
    (cochainsMap (ContinuousMonoidHom.id G)
      (PointwiseHom.topRepMap S.incl S.incl_equivariant)).f 1 (S.splittingCochain s) =
      ((TopRep.homogeneousCochains (PointwiseHom.topRep G C B)).d 0 1).hom
        (S.sectionCochain s) := by
  apply Subtype.ext
  refine ContinuousMap.ext fun g₀ => ContinuousMap.ext fun g₁ => ?_
  refine (?_ : _ = _).trans (d_orbitCochain_apply _ _ _ g₀ g₁).symm
  refine PointwiseHom.ext fun c' => ?_
  have key : S.incl ((g₁ • s -ᵥ g₀ • s : PointwiseHom G C A) c') =
      (g₁ • PointwiseHom.of G s.toAddMonoidHom - g₀ • PointwiseHom.of G s.toAddMonoidHom :
        PointwiseHom G C B) c' := by
    simp
  exact (PointwiseHom.postcompCLM_apply _ _ c').trans key

variable [CompactSpace G]

/-- The connecting map with the splitting class on the right: `δ [c] = (-1)ᵐ [c] ⌣ [γ]`. -/
private theorem delta_π_eq_flip_cup (s : S.AddSection) (m : ℕ)
    (c : cocycles (ofDiscreteModule ℤ G C) m) :
    (S.delta m).hom (π _ m c) = (-1 : ℤ) ^ m • (PointwiseHom.evalTopPairing G C A).flip.cup m 1
      (π _ m c)
      ((PointwiseHom.topRep G C A).cochainClass 1 (S.splittingCochain s)
        (S.d_splittingCochain s)) := by
  set Γ := (TopRep.homogeneousCochains (PointwiseHom.topRep G C A)).cyclesMkOfEq
    (S.splittingCochain s) (1 + 1) (CochainComplex.next ℕ 1) (S.d_splittingCochain s)
  -- `d (c ⌣ σ) = (-1)ᵐ c ⌣ dσ` by the Leibniz rule, `c` being a cocycle
  have hd := (PointwiseHom.evalTopPairing G C B).flip.cupCochain_leibniz m 0
    ((TopRep.homogeneousCochains _).iCycles m c) (S.sectionCochain s)
  rw [(TopRep.homogeneousCochains _).d_iCycles_apply (m + 1) c, _root_.map_zero,
    LinearMap.zero_apply, _root_.map_zero, zero_add] at hd
  have hz : (S.continuousCochainsShortExact.f.f (m + 1)).hom
      ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G A)).iCycles (m + 1)
        ((-1 : ℤ) ^ m • (PointwiseHom.evalTopPairing G C A).flip.cupCocycles m 1 c Γ)) =
      (S.continuousCochainsShortExact.X₂.d m (m + 1)).hom
        ((PointwiseHom.evalTopPairing G C B).flip.cupCochain m 0
          ((TopRep.homogeneousCochains _).iCycles m c) (S.sectionCochain s)) := by
    rw [map_zsmul, S.continuousCochainsShortExact_f_f_apply, map_zsmul,
      TopPairing.iCycles_cupCocycles, HomologicalComplex.iCycles_cyclesMkOfEq]
    -- the scalar actions are the `zsmul` and the `Module ℤ` ones
    exact (congrArg _ (((PointwiseHom.evalTopPairing G C A).flip.cupCochain_cochainsMap_left_id
      (PointwiseHom.evalTopPairing G C B).flip (PointwiseHom.topRepMap S.incl S.incl_equivariant)
      _ (ofDiscreteModulePair_evalTopPairing_flip (C := C) S.incl
        S.incl_equivariant) m 1 _ _).trans
        (congrArg _ (S.cochainsMap_incl_splittingCochain s)))).trans
      ((int_smul_eq_zsmul _ _ _).symm.trans hd.symm)
  rw [TopRep.cochainClass_def, TopPairing.cup_π,
    S.delta_apply m c _ (S.proj_cupCochain_sectionCochain s m _) _ hz, map_zsmul]

/-- **The connecting map is the cup product with the splitting class** (Harpaz–Wittenberg,
Lemma 5.5): for a short exact sequence `0 → A → B → C → 0` of discrete `G`-modules that splits
additively, the connecting map `δ : Hᵐ(G, C) → Hᵐ⁺¹(G, A)` is `x ↦ [γ] ⌣ x`, the cup product formed
with the evaluation pairing `Hom_pt(C, A) × C → A`, transported from degree `1 + m` to `m + 1`. -/
theorem delta_eq_cup_canonicalSplittingClass [Nonempty S.AddSection] (m : ℕ)
    (x : continuousCohomology m (ofDiscreteModule ℤ G C)) :
    (S.delta m).hom x = (degreeCast (ofDiscreteModule ℤ G A) (Nat.add_comm 1 m)).hom
      ((PointwiseHom.evalTopPairing G C A).cup 1 m S.canonicalSplittingClass x) := by
  obtain ⟨c, rfl⟩ :=
    (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C)).homologyπ_surjective m x
  obtain ⟨s⟩ := ‹Nonempty S.AddSection›
  rw [S.canonicalSplittingClass_eq s, TopPairing.cup_gradedComm,
    degreeCast_hom_degreeCast_hom_apply, degreeCast_rfl, Iso.refl_hom, ConcreteCategory.id_apply,
    one_mul, S.delta_π_eq_flip_cup s]
  -- the two sides use the `zsmul` and the `Module ℤ` scalar actions on cohomology
  exact (int_smul_eq_zsmul _ _ _).symm

end ContCohomology.DiscreteShortExact

end TauCeti
