/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Lift
public import TauCeti.Topology.FiberBundle.Associated.Section
public import TauCeti.Topology.Homotopy.SerreFibration.TotalSpace

/-!
# The connectivity of a classifying map

Let `P → B` and `Q → B'` be principal `G`-bundles, and let `Φ : P → Q` be a continuous equivariant
map of their total spaces covering `f : B → B'`. If the total space of `Q` is weakly contractible
and that of `P` is `(n - 1)`-connected, then `f` is `n`-connected
(`TauCeti.PrincipalBundle.isNConnected_of_equivariant`). So a principal bundle with highly connected
total space has a base which approximates the classifying space of `G`, and any two bases of
principal `G`-bundles with weakly contractible total spaces which are related by an equivariant map
are weakly homotopy equivalent
(`TauCeti.PrincipalBundle.isWeakHomotopyEquivalence_of_equivariant`).

The proof compares both bases with the space `P ×_G Q` of classes `[p, q] = [p · g, q · g]`, the
total space of the bundle over `B` with fibre the total space of `Q`, on which `G` acts on the left
by `g • q = q · g⁻¹`. It has two projections:

* `P ×_G Q → B` is a fibre bundle with weakly contractible fibre `Q`, hence a weak homotopy
  equivalence;
* `P ×_G Q → B'` is locally trivial with fibre `P`, hence `n`-connected.

The map `Φ` defines the section `[p] ↦ [p, Φ p]` of the first projection, which is therefore a weak
homotopy equivalence, and `f` is this section followed by the second projection.

## References

* T. tom Dieck, *Algebraic Topology*, EMS Textbooks in Mathematics, 2008, §14.4.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §§10–13.
-/

public section

noncomputable section

open Bundle CategoryTheory MulOpposite Set Topology
open scoped Topology.Homotopy

namespace TauCeti.PrincipalBundle

variable {G B B' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace B] [TopologicalSpace B']
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {Q : B' → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

/-- The left action `g • q = q · g⁻¹` of `G` on the total space of a principal `G`-bundle. -/
private local instance leftAction : MulAction G (TotalSpace G Q) :=
  MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom

omit [TopologicalSpace B'] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [PrincipalBundle G Q] in
private theorem leftAction_smul (g : G) (q : TotalSpace G Q) : g • q = op g⁻¹ • q := rfl

private local instance leftAction_continuousSMul : ContinuousSMul G (TotalSpace G Q) :=
  MulAction.continuousSMul_compHom (continuous_op.comp continuous_inv)

variable (G Q) in
/-- The projection of a principal bundle as a continuous map. -/
private def projMap : C(TotalSpace G Q, B') := ⟨TotalSpace.proj, FiberBundle.continuous_proj G Q⟩

omit [IsTopologicalGroup G] [PrincipalBundle G Q] in
private theorem projMap_smul (g : G) (q : TotalSpace G Q) : projMap G Q (g • q) = projMap G Q q :=
  rfl

variable (P Q) in
/-- The projection `P ×_G Q → B'` is locally trivial with fibre the total space of `P`: a chart of
`Q` with its fibre coordinate inverted intertwines the left actions. -/
private theorem exists_trivialization_snd (b : B') :
    ∃ e : Trivialization (TotalSpace G P)
      (AssociatedBundle.totalSpaceLift G P (projMap G Q) projMap_smul), b ∈ e.baseSet := by
  refine AssociatedBundle.exists_trivialization_totalSpaceLift P projMap_smul (fun b ↦ ?_) b
  refine ⟨(trivializationAt G Q b).transFiberHomeomorph (Homeomorph.inv G),
    mem_baseSet_trivializationAt G Q b, fun g ⟨x, q⟩ hq ↦ ?_⟩
  -- `g` acts on the total space as `op g⁻¹`, and the new chart inverts the fibre coordinate.
  have h : ((trivializationAt G Q b).transFiberHomeomorph (Homeomorph.inv G) (g • ⟨x, q⟩)).2 =
      g * ((trivializationAt G Q b).transFiberHomeomorph (Homeomorph.inv G) ⟨x, q⟩).2 := by
    rw [Trivialization.transFiberHomeomorph_apply, Trivialization.transFiberHomeomorph_apply,
      leftAction_smul, TotalSpace.smul_mk,
      (trivializationAt G Q b).snd_apply_smul (b := x) hq q g⁻¹]
    dsimp only
    rw [Homeomorph.coe_inv, mul_inv_rev, inv_inv]
  -- The chart is a trivialization of `TotalSpace.proj`, which `projMap G Q` unfolds to.
  exact h

variable {f : C(B, B')} {Φ : TotalSpace G P → TotalSpace G Q} {n : ℕ}

/-- **A classifying map is as connected as the total space it classifies.** Let `P → B` and
`Q → B'` be principal `G`-bundles, `B` nonempty, and let `Φ` be a continuous equivariant map of
their total spaces covering `f : B → B'`. If the total space of `Q` is weakly contractible and the
homotopy groups of the total space of `P` vanish in degrees below `n`, then `f` is `n`-connected. -/
theorem isNConnected_of_equivariant [Nonempty B] (hΦ : Continuous Φ)
    (hΦG : ∀ (g : G) x, Φ (op g • x) = op g • Φ x) (hΦf : ∀ x, (Φ x).proj = f x.proj)
    (hP : ∀ (x : TotalSpace G P) k, k < n → Subsingleton (π_ k (TotalSpace G P) x))
    (hQ : ∀ (x : TotalSpace G Q) k, Subsingleton (π_ k (TotalSpace G Q) x)) :
    f.IsNConnected n := by
  have hne (b : B) : Nonempty (P b) := nonempty_fiber_of_nonempty G P b
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have : Nonempty (TotalSpace G P) := (hne b₀).map (TotalSpace.mk b₀)
  have : Nonempty (TotalSpace G Q) := this.map Φ
  -- The section `[p] ↦ [p, Φ p]` of `P ×_G Q → B`.
  let s := AssociatedBundle.continuousSectionEquiv.symm
    ⟨⟨Φ, hΦ⟩, fun b p g ↦ by rw [leftAction_smul, inv_inv]; exact hΦG g ⟨b, p⟩⟩
  let σ : C(B, TotalSpace (TotalSpace G Q) (AssociatedBundle G P (TotalSpace G Q))) :=
    ⟨fun b ↦ ⟨b, s.val b⟩, s.property⟩
  have hσ : σ.IsWeakHomotopyEquivalence :=
    (FiberBundle.isWeakHomotopyEquivalence_proj (TotalSpace G Q)
      (AssociatedBundle G P (TotalSpace G Q)) hQ).postcomp_iff.1
        ContinuousMap.IsWeakHomotopyEquivalence.id
  -- The section followed by the projection to `B'` is `f`.
  have hf : f = (AssociatedBundle.totalSpaceLift G P (projMap G Q) projMap_smul).comp σ := by
    ext b
    obtain ⟨p⟩ := hne b
    have h := AssociatedBundle.totalSpaceLift_mk (q := projMap G Q) projMap_smul p (Φ ⟨b, p⟩)
    have hs : s.val b = AssociatedBundle.mk G p (Φ ⟨b, p⟩) :=
      AssociatedBundle.continuousSectionEquiv_symm_apply _ p
    rw [← hs] at h
    exact (hΦf ⟨b, p⟩).symm.trans h.symm
  rw [hf]
  -- The projection `P ×_G Q → B'` is locally trivial with fibre the total space of `P`.
  exact hσ.isNConnected_comp_iff'.2
    (isNConnected_of_exists_trivialization (exists_trivialization_snd (G := G) P Q) hP)

/-- **Classifying spaces are unique up to weak homotopy equivalence.** An equivariant map between
the total spaces of two principal `G`-bundles, both weakly contractible, covers a weak homotopy
equivalence of the bases. -/
theorem isWeakHomotopyEquivalence_of_equivariant [Nonempty B] (hΦ : Continuous Φ)
    (hΦG : ∀ (g : G) x, Φ (op g • x) = op g • Φ x) (hΦf : ∀ x, (Φ x).proj = f x.proj)
    (hP : ∀ (x : TotalSpace G P) k, Subsingleton (π_ k (TotalSpace G P) x))
    (hQ : ∀ (x : TotalSpace G Q) k, Subsingleton (π_ k (TotalSpace G Q) x)) :
    f.IsWeakHomotopyEquivalence :=
  ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun _ ↦
    isNConnected_of_equivariant hΦ hΦG hΦf (fun x k _ ↦ hP x k) hQ

end TauCeti.PrincipalBundle
