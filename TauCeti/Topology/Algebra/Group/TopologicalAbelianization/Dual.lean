/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import TauCeti.Topology.Algebra.Group.OpenKerHom
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift

import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Open-kernel `ℚ/ℤ`-characters of the topological abelianization

For a topological group `G` and a commutative group `A`, every homomorphism `χ ∈ openKerHom G A`
has open (hence closed) kernel, so it factors through `TopologicalAbelianization G` via
`TopologicalAbelianization.liftOfIsClosedKer`, yielding a group homomorphism
`TauCeti.openKerHom.lift : openKerHom G A →* (TopologicalAbelianization G →* A)` whose values
have open kernel (`TauCeti.openKerHom.isOpen_ker_lift`).

Taking `A = Multiplicative (AddCircle (1 : ℚ))` (that is, `ℚ/ℤ` written multiplicatively) over a
nonarchimedean group `G` (in particular, any `ZeroDimensionalSpace` and
`WeaklyLocallyCompactSpace` group via
`TauCeti.IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace`, covering profinite
groups), these lifted open-kernel characters separate closed subgroups and points of
`TopologicalAbelianization G` (`TauCeti.mem_of_forall_openKerHom_lift_eq_one`,
`TauCeti.eq_of_forall_openKerHom_lift_eq`). When `G` is also compact, homomorphisms into
`TopologicalAbelianization G` can be constructed from prescribed character pairings
(`TauCeti.exists_hom_openKerHom_lift_eq`), and continuity of a homomorphism into
`TopologicalAbelianization G` is detected one character at a time
(`MonoidHom.continuous_iff_forall_isOpen_ker_comp_topologicalAbelianization`).

## Main definitions and results

* `TauCeti.openKerHom.lift`, `TauCeti.openKerHom.lift_mk`, and
  `TauCeti.openKerHom.isOpen_ker_lift`: the group homomorphism lifting bundled elements of
  `openKerHom G A` to `TopologicalAbelianization G →* A`.
* `TauCeti.mem_of_forall_openKerHom_lift_eq_one` and `TauCeti.eq_of_forall_openKerHom_lift_eq`:
  lifted open-kernel `ℚ/ℤ`-characters separate closed subgroups and points of
  `TopologicalAbelianization G` for nonarchimedean `G`.
* `TauCeti.exists_hom_openKerHom_lift_eq`: existence of a homomorphism into
  `TopologicalAbelianization G` realizing a prescribed character pairing.
* `MonoidHom.continuous_iff_forall_isOpen_ker_comp_topologicalAbelianization`: a homomorphism into
  `TopologicalAbelianization G` is continuous if and only if its composite with every lifted
  open-kernel `ℚ/ℤ`-character has open kernel.

## Provenance

Adapted from `New.QZChar.mem_of_forall_abelianLift`, `New.QZChar.abelianization_ext`,
`New.QZChar.exists_hom_abelianLift_eq`, and `New.QZChar.continuous_iff_forall_isOpen_ker_comp` in
`src/Lib/General/Groups/ProfiniteCharacters.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Springer, 2010, §2.9.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter IV.
-/

public section

open Subgroup QuotientGroup MonoidHom

namespace TauCeti

open TopologicalAbelianization

/-- The factorization of bundled open-kernel homomorphisms `openKerHom G A` through
`TopologicalAbelianization G`, as a group homomorphism. -/
def openKerHom.lift {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup A] : openKerHom G A →* (TopologicalAbelianization G →* A) where
  toFun χ := liftOfIsClosedKer χ.val (χ.val.ker.isClosed_of_isOpen (mem_openKerHom.1 χ.property))
  map_one' := by ext g; simp
  map_mul' χ ψ := by ext g; simp

/-- On the class of `g : G`, `openKerHom.lift χ` evaluates to `χ.val g`. -/
@[simp]
theorem openKerHom.lift_mk {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup A] (χ : openKerHom G A) (g : G) :
    openKerHom.lift χ (g : TopologicalAbelianization G) = χ.val g := by
  simp [openKerHom.lift]

/-- The lifted homomorphism `openKerHom.lift χ` has open kernel in `TopologicalAbelianization G`. -/
theorem openKerHom.isOpen_ker_lift {G A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup A] (χ : openKerHom G A) :
    IsOpen ((openKerHom.lift χ).ker : Set (TopologicalAbelianization G)) := by
  simpa [openKerHom.lift] using isOpen_ker_liftOfIsClosedKer χ.val (mem_openKerHom.1 χ.property)

variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]

/-- In a nonarchimedean group `G`, an element `σ` of `TopologicalAbelianization G` lies in a
closed subgroup `H` as soon as it is killed by every lifted open-kernel `ℚ/ℤ`-character that kills
`H`. -/
theorem mem_of_forall_openKerHom_lift_eq_one {H : Subgroup (TopologicalAbelianization G)}
    (hH : IsClosed (H : Set (TopologicalAbelianization G))) {σ : TopologicalAbelianization G}
    (hσ : ∀ χ : openKerHom G (Multiplicative (AddCircle (1 : ℚ))),
      H ≤ (openKerHom.lift χ).ker → openKerHom.lift χ σ = 1) :
    σ ∈ H := by
  let π : G →* TopologicalAbelianization G ⧸ H :=
    (mk' H).comp (mk' (commutator G).topologicalClosure)
  have hker (g : G) : g ∈ π.ker ↔ (g : TopologicalAbelianization G) ∈ H :=
    QuotientGroup.eq_one_iff _
  have hclosed : IsClosed (π.ker : Set G) := by
    have hset : (π.ker : Set G) = (mk' (commutator G).topologicalClosure) ⁻¹' (H : Set _) :=
      Set.ext hker
    rw [hset]
    exact hH.preimage QuotientGroup.continuous_mk
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective σ
  by_contra hnot
  obtain ⟨χ, hχ_open, hχ_ker, hne⟩ :=
    π.exists_isOpen_ker_apply_ne_one_of_notMem_ker τ hclosed (mt (hker τ).1 hnot)
  let χ' : openKerHom G (Multiplicative (AddCircle (1 : ℚ))) := ⟨χ, mem_openKerHom.2 hχ_open⟩
  have hHle : H ≤ (openKerHom.lift χ').ker := fun q hq ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    simpa [mem_ker, openKerHom.lift_mk, χ'] using hχ_ker ((hker g).2 hq)
  exact hne (by simpa [openKerHom.lift_mk, χ'] using hσ χ' hHle)

/-- For a nonarchimedean group `G`, lifted open-kernel `ℚ/ℤ`-characters separate points of
`TopologicalAbelianization G`. -/
theorem eq_of_forall_openKerHom_lift_eq {g g' : TopologicalAbelianization G}
    (h : ∀ χ : openKerHom G (Multiplicative (AddCircle (1 : ℚ))),
      openKerHom.lift χ g = openKerHom.lift χ g') :
    g = g' := by
  -- Feeds `QuotientGroup.instT1Space` so `isClosed_singleton` applies on the quotient.
  have _hcl : IsClosed ((commutator G).topologicalClosure : Set G) :=
    Subgroup.isClosed_topologicalClosure _
  refine eq_of_div_eq_one (mem_bot.1
    (mem_of_forall_openKerHom_lift_eq_one isClosed_singleton fun χ _ ↦ ?_))
  rw [map_div, h χ, div_self']

/-- **Existence of homomorphisms into `TopologicalAbelianization G` from character pairings.**
For a compact nonarchimedean group `G` (in particular, any profinite group), any homomorphism
`s : X →* (openKerHom G (Multiplicative (AddCircle (1 : ℚ))) →* Multiplicative (AddCircle (1 : ℚ)))`
is realized by a homomorphism `f : X →* TopologicalAbelianization G`. -/
theorem exists_hom_openKerHom_lift_eq [CompactSpace G] {X : Type*} [Monoid X]
    (s : X →* (openKerHom G (Multiplicative (AddCircle (1 : ℚ))) →*
      Multiplicative (AddCircle (1 : ℚ)))) :
    ∃ f : X →* TopologicalAbelianization G,
      ∀ (χ : openKerHom G (Multiplicative (AddCircle (1 : ℚ)))) (x : X),
        openKerHom.lift χ (f x) = s x χ := by
  choose g hg using fun x : X ↦ exists_forall_openKerHom_apply_eq (s x)
  have hone : ((g 1 : G) : TopologicalAbelianization G) = 1 :=
    eq_of_forall_openKerHom_lift_eq fun χ ↦ by simp [hg]
  have hmul (x y : X) :
      ((g (x * y) : G) : TopologicalAbelianization G) =
        (g x : TopologicalAbelianization G) * (g y : TopologicalAbelianization G) :=
    eq_of_forall_openKerHom_lift_eq fun χ ↦ by simp [hg]
  exact ⟨{ toFun := fun x ↦ (g x : TopologicalAbelianization G)
           map_one' := hone
           map_mul' := hmul },
    fun χ x ↦ (openKerHom.lift_mk χ (g x)).trans (hg x χ)⟩

end TauCeti

/-- A homomorphism `f : H →* TopologicalAbelianization G` from a group with continuous left
translations into the topological abelianization of a compact nonarchimedean group `G` is
continuous if and only if its composite with every lifted open-kernel `ℚ/ℤ`-character has open
kernel. -/
theorem MonoidHom.continuous_iff_forall_isOpen_ker_comp_topologicalAbelianization
    {G H : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [ContinuousConstSMul H H]
    (f : H →* TopologicalAbelianization G) :
    Continuous f ↔
      ∀ χ : TauCeti.openKerHom G (Multiplicative (AddCircle (1 : ℚ))),
        IsOpen (((TauCeti.openKerHom.lift χ).comp f).ker : Set H) := by
  let _ : TopologicalSpace (Multiplicative (AddCircle (1 : ℚ))) := ⊥
  have _ : DiscreteTopology (Multiplicative (AddCircle (1 : ℚ))) := ⟨rfl⟩
  have h_emb : Topology.IsClosedEmbedding
      (fun (q : TopologicalAbelianization G)
          (χ : TauCeti.openKerHom G (Multiplicative (AddCircle (1 : ℚ)))) ↦
        TauCeti.openKerHom.lift χ q) :=
    (continuous_pi fun (χ : TauCeti.openKerHom G (Multiplicative (AddCircle (1 : ℚ)))) ↦
      (TauCeti.openKerHom.lift χ).continuous_of_isOpen_ker
        (TauCeti.openKerHom.isOpen_ker_lift χ)).isClosedEmbedding
      fun _ _ heq ↦ TauCeti.eq_of_forall_openKerHom_lift_eq (congrFun heq)
  rw [h_emb.continuous_iff, continuous_pi_iff]
  exact forall_congr' fun χ ↦ ((TauCeti.openKerHom.lift χ).comp f).continuous_iff_isOpen_ker
