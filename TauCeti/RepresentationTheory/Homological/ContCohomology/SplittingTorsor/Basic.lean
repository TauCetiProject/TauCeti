/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Torsor.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Pointwise

/-!
# The splitting torsor of a short exact sequence of discrete modules

Let `0 → A → B → C → 0` be a short exact sequence of discrete `G`-modules, carried by
`TauCeti.ContCohomology.DiscreteShortExact`, that admits an additive section (this assumption
underlies the torsor, both splitting classes, and both cup-product formulas below). Its *additive*
sections, the additive maps `s : C → B` with `proj ∘ s = id`, need not be equivariant. They form a torsor under the group
`Hom_pt(C, A)` of additive maps `C → A` (two sections differ by a map `C → A`), and `G` acts on
them by conjugation, `(g • s)(c) = g • s(g⁻¹ • c)`, compatibly with the conjugation action on
`Hom_pt(C, A)`. The defect of a section from equivariance is the *splitting cocycle*

```text
γ(g) = g • s -ᵥ s,    incl (γ(g)(c)) = g • s(g⁻¹ • c) - s(c),
```

a continuous `1`-cocycle with values in `TauCeti.PointwiseHom G C A`, the additive maps `C → A`
with the topology of pointwise convergence. Replacing `s` by `u +ᵥ s` changes `γ` by the coboundary
`d⁰ u`, so the class `[γ] ∈ H¹(G, Hom_pt(C, A))` depends only on the sequence, and it vanishes
exactly when the sequence has an equivariant additive section.

The pointwise topology matters: for `C` not finitely generated, `γ` is in general not continuous
for the discrete topology on `Hom(C, A)`, although it always is for the pointwise one, since each
`g ↦ γ(g)(c)` is continuous. For finitely generated `C` the two topologies agree
(`TauCeti.PointwiseHom.internalHomHomeomorph`).

The connecting maps `δ⁰ : H⁰(G, C) → H¹(G, A)` and `δ¹ : H¹(G, C) → H²(G, A)` of the sequence
are the `(1, 0)` and `(1, 1)` cup products with the splitting class, formed with the evaluation
pairing `Hom_pt(C, A) × C → A`.

## Main definitions

* `TauCeti.ContCohomology.DiscreteShortExact.AddSection`: the additive sections of the projection.
* The `AddTorsor (TauCeti.PointwiseHom G C A)` structure on additive sections, with
  `(u +ᵥ s)(c) = s(c) + incl (u c)` and `incl ((s -ᵥ t) c) = s c - t c`, and the conjugation
  `MulAction` of `G`.
* `TauCeti.ContCohomology.DiscreteShortExact.splittingCocycle`: the cocycle `g ↦ g • s -ᵥ s`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitSplittingClass`: its class in
  `H¹(G, Hom_pt(C, A))`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitDiscreteSplittingClass`: the splitting class
  in `H¹(G, InternalHom G C A)` for finitely generated `C`.

## Main statements

* `TauCeti.ContCohomology.DiscreteShortExact.nonempty_addSection_iff`: additive sections exist
  exactly when the inclusion `A → B` has an additive retraction.
* `TauCeti.ContCohomology.DiscreteShortExact.splittingCocycle_mem_Z1`: the splitting cocycle is a
  continuous `1`-cocycle for the pointwise topology.
* `TauCeti.ContCohomology.DiscreteShortExact.splittingCocycle_vadd`: translating the section by
  `u` adds the coboundary `d⁰ u`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitSplittingClass_eq`: the class is that of the
  splitting cocycle of any additive section.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitSplittingClass_eq_zero_iff`: the class vanishes
  exactly when there is an equivariant additive section.
* `δ⁰ c = [γ] ⌣ c`:
  `TauCeti.ContCohomology.DiscreteShortExact.explicitDelta0_eq_explicitCup10_explicitSplittingClass`
* `δ¹ x = [γ] ⌣ x`:
  `TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1_eq_explicitCup11_explicitSplittingClass`

## References

* Y. Harpaz, O. Wittenberg, *The Massey vanishing conjecture for number fields*, §5, Lemma 5.5:
  the splitting cocycle and the formula for the connecting map as a cup product with its class.
  The source works with the discrete topology on `Hom(C, A)`, which is correct for finitely
  generated `C`; the pointwise topology used here removes that restriction.
-/

public section

namespace TauCeti.ContCohomology

namespace DiscreteShortExact

universe u vA vB vC

section AddSection

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- An additive section of the projection of a short exact sequence `0 → A → B → C → 0` of
discrete `G`-modules: an additive homomorphism `s : C → B` with `proj (s c) = c`. It need not be
`G`-equivariant; `TauCeti.ContCohomology.DiscreteShortExact.splittingCocycle` measures the
failure. -/
structure AddSection where
  /-- The underlying additive homomorphism `C → B`. -/
  toAddMonoidHom : C →+ B
  /-- The section lies over the identity of `C`. -/
  proj_apply' : ∀ c : C, S.proj (toAddMonoidHom c) = c

namespace AddSection

variable {S}

instance : FunLike S.AddSection C B where
  coe s := s.toAddMonoidHom
  coe_injective s t h := by
    cases s
    cases t
    congr
    exact DFunLike.coe_injective h

instance : AddMonoidHomClass S.AddSection C B where
  map_add s := s.toAddMonoidHom.map_add
  map_zero s := s.toAddMonoidHom.map_zero

@[ext]
theorem ext {s t : S.AddSection} (h : ∀ c, s c = t c) : s = t :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toAddMonoidHom (s : S.AddSection) : ⇑s.toAddMonoidHom = s := (rfl)

@[simp]
theorem coe_mk (s : C →+ B) (hs : ∀ c : C, S.proj (s c) = c) :
    ⇑(⟨s, hs⟩ : S.AddSection) = s := (rfl)

/-- A section lies over the identity of `C`. -/
@[simp]
theorem proj_apply (s : S.AddSection) (c : C) : S.proj (s c) = c :=
  s.proj_apply' c

/-- The difference `s - t` of two sections takes values in the image of `incl`, by exactness. -/
theorem sub_mem_range (s t : S.AddSection) (c : C) :
    (s.toAddMonoidHom - t.toAddMonoidHom) c ∈ S.incl.range := by
  rw [← S.exact.addMonoidHom_ker_eq, AddMonoidHom.mem_ker]
  simp

end AddSection

/-- **Additive sections exist exactly when the sequence splits additively**, that is, when the
inclusion `A → B` has an additive retraction. This is Mathlib's splitting lemma
`Function.Exact.split_tfae` over `ℤ`. -/
theorem nonempty_addSection_iff :
    Nonempty S.AddSection ↔ ∃ r : B →+ A, ∀ a : A, r (S.incl a) = a := by
  have h := (Function.Exact.split_tfae (R := ℤ) (f := S.incl.toIntLinearMap)
    (g := S.proj.toIntLinearMap) S.exact S.incl_injective S.proj_surjective).out 1 2
  constructor
  · rintro ⟨s⟩
    obtain ⟨r, hr⟩ := h.1 ⟨s.toAddMonoidHom.toIntLinearMap, LinearMap.ext s.proj_apply⟩
    exact ⟨r.toAddMonoidHom, LinearMap.congr_fun hr⟩
  · rintro ⟨r, hr⟩
    obtain ⟨s, hs⟩ := h.2 ⟨r.toIntLinearMap, LinearMap.ext hr⟩
    exact ⟨⟨s.toAddMonoidHom, LinearMap.congr_fun hs⟩⟩

/-! ### The torsor structure -/

/-- Sections are translated by additive maps `u : C → A`: `(u +ᵥ s)(c) = s(c) + incl (u c)`. -/
instance : VAdd (PointwiseHom G C A) S.AddSection where
  vadd u s := ⟨s.toAddMonoidHom + S.incl.comp (PointwiseHom.evalPairing u), fun c => by simp⟩

/-- The underlying additive map of a translated section. -/
theorem AddSection.toAddMonoidHom_vadd (u : PointwiseHom G C A) (s : S.AddSection) :
    (u +ᵥ s).toAddMonoidHom = s.toAddMonoidHom + S.incl.comp (PointwiseHom.evalPairing u) := (rfl)

@[simp]
theorem AddSection.vadd_apply (u : PointwiseHom G C A) (s : S.AddSection) (c : C) :
    (u +ᵥ s) c = s c + S.incl (u c) := by
  rw [← AddSection.coe_toAddMonoidHom, AddSection.toAddMonoidHom_vadd]
  simp [PointwiseHom.evalPairing_apply]

/-- Two sections differ by an additive map `C → A`, characterized by
`TauCeti.ContCohomology.DiscreteShortExact.AddSection.incl_vsub_apply`. -/
noncomputable instance : VSub (PointwiseHom G C A) S.AddSection where
  vsub s t := PointwiseHom.of G <|
    (AddMonoidHom.ofInjective S.incl_injective).symm.toAddMonoidHom.comp
      ((s.toAddMonoidHom - t.toAddMonoidHom).codRestrict S.incl.range (s.sub_mem_range t))

/-- The difference of two sections, as the preimage under `incl` of `s - t`. -/
theorem AddSection.vsub_def (s t : S.AddSection) :
    (s -ᵥ t : PointwiseHom G C A) = PointwiseHom.of G
      ((AddMonoidHom.ofInjective S.incl_injective).symm.toAddMonoidHom.comp
        ((s.toAddMonoidHom - t.toAddMonoidHom).codRestrict S.incl.range (s.sub_mem_range t))) :=
  (rfl)

/-- The difference of two sections, viewed in `B`. -/
@[simp]
theorem AddSection.incl_vsub_apply (s t : S.AddSection) (c : C) :
    S.incl ((s -ᵥ t : PointwiseHom G C A) c) = s c - t c := by
  rw [AddSection.vsub_def, PointwiseHom.of_apply, AddMonoidHom.comp_apply,
    ← AddMonoidHom.ofInjective_apply S.incl_injective]
  simp

instance : AddAction (PointwiseHom G C A) S.AddSection where
  zero_vadd s := AddSection.ext fun c => by simp
  add_vadd u v s := AddSection.ext fun c => by simp [add_assoc, add_comm]

/-- **The additive sections form a torsor** under the additive maps `C → A`, as soon as there is
one. -/
noncomputable instance [Nonempty S.AddSection] :
    AddTorsor (PointwiseHom G C A) S.AddSection where
  vsub_vadd' s t := AddSection.ext fun c => by simp
  vadd_vsub' u s := PointwiseHom.ext fun c => S.incl_injective (by simp)

end AddSection

/-! ### The conjugation action and the splitting cocycle -/

section Conjugation

variable {G : Type u} [Group G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- `G` acts on additive sections by conjugation, `(g • s)(c) = g • s(g⁻¹ • c)`. -/
instance : SMul G S.AddSection where
  smul g s := ⟨homAction g s.toAddMonoidHom, fun c => by
    rw [homAction_apply, S.proj_equivariant, AddSection.coe_toAddMonoidHom,
      AddSection.proj_apply, smul_inv_smul]⟩

/-- The underlying additive map of a conjugated section. -/
theorem AddSection.toAddMonoidHom_smul (g : G) (s : S.AddSection) :
    (g • s).toAddMonoidHom = homAction g s.toAddMonoidHom := (rfl)

@[simp]
theorem AddSection.smul_apply (g : G) (s : S.AddSection) (c : C) :
    (g • s) c = g • s (g⁻¹ • c) := by
  rw [← AddSection.coe_toAddMonoidHom, AddSection.toAddMonoidHom_smul, homAction_apply,
    AddSection.coe_toAddMonoidHom]

instance : MulAction G S.AddSection where
  one_smul s := AddSection.ext fun c => by simp
  mul_smul g h s := AddSection.ext fun c => by simp [mul_smul]

/-- A section is fixed by `g` exactly when it commutes with the action of `g`. -/
theorem AddSection.smul_eq_self_iff {g : G} {s : S.AddSection} :
    g • s = s ↔ ∀ c : C, s (g • c) = g • s c := by
  have hconj := homAction_eq_self_iff (G := G) (g := g) (φ := s.toAddMonoidHom)
  simp only [AddSection.coe_toAddMonoidHom] at hconj
  rw [← hconj, AddSection.ext_iff, DFunLike.ext_iff]
  simp only [← AddSection.coe_toAddMonoidHom, AddSection.toAddMonoidHom_smul]

/-- Conjugation is compatible with translation. -/
theorem AddSection.smul_vadd (g : G) (u : PointwiseHom G C A) (s : S.AddSection) :
    g • (u +ᵥ s) = (g • u) +ᵥ (g • s) :=
  AddSection.ext fun c => by simp [S.incl_equivariant]

/-- Conjugation is compatible with differences of sections. -/
theorem AddSection.smul_vsub (g : G) (s t : S.AddSection) :
    (g • s -ᵥ g • t : PointwiseHom G C A) = g • (s -ᵥ t) :=
  PointwiseHom.ext fun c => S.incl_injective (by simp [S.incl_equivariant, smul_sub])

/-- **The splitting cocycle** of an additive section `s`, `γ(g) = g • s -ᵥ s`: the map
`c ↦ g • s(g⁻¹ • c) - s(c)`, with values in `A`. -/
noncomputable def splittingCocycle (s : S.AddSection) : G → PointwiseHom G C A :=
  fun g => g • s -ᵥ s

theorem splittingCocycle_apply (s : S.AddSection) (g : G) :
    S.splittingCocycle s g = g • s -ᵥ s := (rfl)

/-- The splitting cocycle, viewed in `B`. -/
@[simp]
theorem incl_splittingCocycle_apply (s : S.AddSection) (g : G) (c : C) :
    S.incl (S.splittingCocycle s g c) = g • s (g⁻¹ • c) - s c := by
  simp [splittingCocycle_apply]

/-- The splitting cocycle satisfies the `1`-cocycle identity `γ(gh) = g • γ(h) + γ(g)`. -/
theorem isCocycle₁_splittingCocycle (s : S.AddSection) :
    groupCohomology.IsCocycle₁ (S.splittingCocycle s) := fun g h => by
  have : Nonempty S.AddSection := ⟨s⟩
  simp only [splittingCocycle_apply]
  rw [← AddSection.smul_vsub, ← mul_smul, vsub_add_vsub_cancel]

/-- **Translating a section by `u` adds the coboundary `d⁰ u`** to its splitting cocycle. -/
theorem splittingCocycle_vadd (u : PointwiseHom G C A) (s : S.AddSection) :
    S.splittingCocycle (u +ᵥ s) = d0 G (PointwiseHom G C A) u + S.splittingCocycle s := by
  have : Nonempty S.AddSection := ⟨s⟩
  funext g
  simp only [splittingCocycle_apply, AddSection.smul_vadd, vadd_vsub_vadd_comm, Pi.add_apply,
    d0_apply]

/-- The splitting cocycle of a section vanishes exactly when the section is equivariant. -/
theorem splittingCocycle_eq_zero_iff (s : S.AddSection) :
    S.splittingCocycle s = 0 ↔ ∀ g : G, g • s = s := by
  have : Nonempty S.AddSection := ⟨s⟩
  simp only [funext_iff, Pi.zero_apply, splittingCocycle_apply, vsub_eq_zero_iff_eq]

section Topology

variable [TopologicalSpace G] [ContinuousInv G] [ContinuousSMul G B] [ContinuousSMul G C]

/-- **The splitting cocycle is continuous** for the pointwise topology on `Hom_pt(C, A)`: each
`g ↦ γ(g)(c)` is continuous because `B` and `C` are discrete. -/
theorem continuous_splittingCocycle (s : S.AddSection) : Continuous (S.splittingCocycle s) :=
  PointwiseHom.continuous_iff.2 fun c => continuous_of_injective_comp S.incl_injective <| by
    simp only [incl_splittingCocycle_apply]
    exact (continuous_id.smul ((continuous_of_discreteTopology (f := s)).comp
      (continuous_inv.smul continuous_const))).sub continuous_const

/-- The splitting cocycle is a continuous `1`-cocycle with values in `Hom_pt(C, A)`. -/
theorem splittingCocycle_mem_Z1 (s : S.AddSection) :
    S.splittingCocycle s ∈ Z1 G (PointwiseHom G C A) :=
  mem_Z1_iff.2 ⟨S.continuous_splittingCocycle s, S.isCocycle₁_splittingCocycle s⟩

variable [ContinuousSMul G A]

/-- **The splitting class** `[γ] ∈ H¹(G, Hom_pt(C, A))` of a sequence that splits additively, in
the explicit inhomogeneous `H1`: the class of the splitting cocycle of an additive section, which
does not depend on the section
(`TauCeti.ContCohomology.DiscreteShortExact.explicitSplittingClass_eq`). -/
noncomputable def explicitSplittingClass [Nonempty S.AddSection] : H1 G (PointwiseHom G C A) :=
  H1pi G _ ⟨S.splittingCocycle (Classical.arbitrary _), S.splittingCocycle_mem_Z1 _⟩

/-- The splitting class is the class of the splitting cocycle of any additive section. -/
theorem explicitSplittingClass_eq [Nonempty S.AddSection] (s : S.AddSection) :
    S.explicitSplittingClass = H1pi G _ ⟨S.splittingCocycle s, S.splittingCocycle_mem_Z1 s⟩ := by
  refine H1pi_eq_iff.2 ?_
  have h := S.splittingCocycle_vadd (Classical.arbitrary S.AddSection -ᵥ s) s
  rw [vsub_vadd] at h
  dsimp only
  rw [h, add_sub_cancel_right]
  exact d0_mem_B1 _

/-- **The splitting class vanishes exactly when the sequence has an equivariant additive
section.** -/
theorem explicitSplittingClass_eq_zero_iff [Nonempty S.AddSection] :
    S.explicitSplittingClass = 0 ↔ ∃ s : S.AddSection, ∀ (g : G) (c : C), s (g • c) = g • s c := by
  simp_rw [← AddSection.smul_eq_self_iff, ← splittingCocycle_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := mem_B1_iff.1 (H1pi_eq_zero_iff.1 h)
    refine ⟨(-u) +ᵥ Classical.arbitrary S.AddSection, funext fun g => ?_⟩
    simp [splittingCocycle_vadd, hu g]
  · rintro ⟨s, hs⟩
    rw [S.explicitSplittingClass_eq s]
    refine H1pi_eq_zero_iff.2 ?_
    dsimp only
    rw [hs]
    exact zero_mem _

/-- **The connecting map `δ⁰` is the cup product with the splitting class**: for an invariant
`c ∈ H⁰(G, C)`, `δ⁰ c = [γ] ⌣ c`, the `(1,0)` cup product formed with the evaluation pairing
`Hom_pt(C, A) × C → A`. On representatives, `δ⁰ c` is the class of `g ↦ γ(g)(c)`. -/
theorem explicitDelta0_eq_explicitCup10_explicitSplittingClass [Nonempty S.AddSection]
    (c : H0 G C) :
    S.explicitDelta0 c =
      explicitCup10 G (PointwiseHom G C A) C A PointwiseHom.evalPairing
        PointwiseHom.continuous_evalPairing PointwiseHom.evalPairing_equivariant
        S.explicitSplittingClass c := by
  obtain ⟨s⟩ := ‹Nonempty S.AddSection›
  rw [S.explicitSplittingClass_eq s]
  refine (S.explicitDelta0_apply c (s.proj_apply c)
    (a := fun g => PointwiseHom.evalPairing (S.splittingCocycle s g) (g • (c : C)))
    fun g => ?_).trans (explicitCup10_mk G _ C A _ _ _
      ⟨S.splittingCocycle s, S.splittingCocycle_mem_Z1 s⟩ c).symm
  simp [c.property g, c.property g⁻¹]

/-- **The explicit splitting class in `H¹(G, InternalHom G C A)`**, for finitely generated `C`:
the image of `TauCeti.ContCohomology.DiscreteShortExact.explicitSplittingClass` under the
identification `Hom_pt(C, A) ≅ InternalHom G C A`. -/
noncomputable def explicitDiscreteSplittingClass [AddMonoid.FG C] [Nonempty S.AddSection] :
    H1 G (InternalHom G C A) :=
  explicitCoeff1Equiv G (PointwiseHom G C A) PointwiseHom.toInternalHom
    (PointwiseHom.internalHomHomeomorph.continuous.congr
      (fun f ↦ PointwiseHom.internalHomHomeomorph_apply f))
    (PointwiseHom.internalHomHomeomorph.symm.continuous.congr
      (fun f ↦ PointwiseHom.internalHomHomeomorph_symm_apply f))
    PointwiseHom.toInternalHom_smul S.explicitSplittingClass

/-- The discrete splitting class is the image of `explicitSplittingClass` under
`PointwiseHom.toInternalHom`. -/
theorem explicitDiscreteSplittingClass_def [AddMonoid.FG C] [Nonempty S.AddSection] :
    S.explicitDiscreteSplittingClass =
      explicitCoeff1Equiv G (PointwiseHom G C A) PointwiseHom.toInternalHom
        (PointwiseHom.internalHomHomeomorph.continuous.congr
          (fun f ↦ PointwiseHom.internalHomHomeomorph_apply f))
        (PointwiseHom.internalHomHomeomorph.symm.continuous.congr
          (fun f ↦ PointwiseHom.internalHomHomeomorph_symm_apply f))
        PointwiseHom.toInternalHom_smul S.explicitSplittingClass :=
  (rfl)

/-- **The explicit discrete splitting class vanishes exactly when the sequence has an equivariant
additive section.** -/
theorem explicitDiscreteSplittingClass_eq_zero_iff [AddMonoid.FG C] [Nonempty S.AddSection] :
    S.explicitDiscreteSplittingClass = 0 ↔
      ∃ s : S.AddSection, ∀ (g : G) (c : C), s (g • c) = g • s c := by
  rw [explicitDiscreteSplittingClass_def, map_eq_zero_iff _ (AddEquiv.injective _),
    S.explicitSplittingClass_eq_zero_iff]

end Topology

/-- **The connecting map `δ¹` at the cochain level** for an additive section `s` and a continuous
`1`-cocycle `f`: on inhomogeneous representatives, `S.incl (evalPairing (γ(g)) (g • f(h)))` equals
`g • s(f(h)) - s(f(gh)) + s(f(g))`. -/
theorem incl_evalPairing_splittingCocycle_apply [TopologicalSpace G]
    (s : S.AddSection) (f : Z1 G C) (g h : G) :
    S.incl (PointwiseHom.evalPairing (S.splittingCocycle s g) (g • (f : G → C) h)) =
      g • s ((f : G → C) h) - s ((f : G → C) (g * h)) + s ((f : G → C) g) := by
  rw [PointwiseHom.evalPairing_apply, S.incl_splittingCocycle_apply, inv_smul_smul,
    (mem_Z1_iff.1 f.property).2 g h, map_add]
  abel

/-- **The explicit connecting map `δ¹` is the cup product with the splitting class**: for a short
exact sequence `0 → A → B → C → 0` of discrete `G`-modules that splits additively,
`δ¹ x = [γ] ⌣ x`, the `(1, 1)` cup product formed with the evaluation pairing
`Hom_pt(C, A) × C → A`. On representatives, `δ¹ [f]` is the class of `(g, h) ↦ γ(g)(g • f(h))`. -/
theorem explicitDelta1_eq_explicitCup11_explicitSplittingClass
    [TopologicalSpace G] [IsTopologicalGroup G]
    [ContinuousSMul G A] [ContinuousSMul G B] [ContinuousSMul G C]
    [Nonempty S.AddSection] (x : H1 G C) :
    S.explicitDelta1 x =
      explicitCup11 G (PointwiseHom G C A) C A PointwiseHom.evalPairing
        PointwiseHom.continuous_evalPairing PointwiseHom.evalPairing_equivariant
        S.explicitSplittingClass x := by
  obtain ⟨s⟩ := ‹Nonempty S.AddSection›
  induction x using QuotientAddGroup.induction_on with
  | _ f =>
    rw [S.explicitSplittingClass_eq s]
    have hcont : Continuous (fun g : G ↦ s ((f : G → C) g)) :=
      (continuous_of_discreteTopology (f := s)).comp (mem_Z1_iff.1 f.property).1
    have hlift : ∀ g : G, S.proj (s ((f : G → C) g)) = (f : G → C) g := fun g ↦ s.proj_apply _
    exact (S.explicitDelta1_apply f hcont hlift
        (S.incl_evalPairing_splittingCocycle_apply s f)).trans
      (explicitCup11_mk G (PointwiseHom G C A) C A PointwiseHom.evalPairing
        PointwiseHom.continuous_evalPairing PointwiseHom.evalPairing_equivariant
        ⟨S.splittingCocycle s, S.splittingCocycle_mem_Z1 s⟩ f).symm

end Conjugation

end DiscreteShortExact

end TauCeti.ContCohomology
