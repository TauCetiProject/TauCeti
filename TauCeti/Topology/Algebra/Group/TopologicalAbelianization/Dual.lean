/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.OpenKer

import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Pontryagin duality for the topological abelianization of a profinite group

For a topological group `G`, any homomorphism `χ : G →* A` into a commutative group `A` with open
kernel factors through `TopologicalAbelianization G` (`TopologicalAbelianization.liftOfIsOpenKer`)
with open kernel (`TopologicalAbelianization.isOpen_ker_liftOfIsOpenKer`).

Taking `A = Multiplicative (AddCircle (1 : ℚ))` (that is, `ℚ/ℤ` written multiplicatively) over a
nonarchimedean group `G` (in particular, any profinite group via
`IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace`), these lifted open-kernel
characters separate closed subgroups and points of `TopologicalAbelianization G`
(`TauCeti.mem_of_forall_liftOfIsOpenKer_eq_one`, `TauCeti.eq_of_forall_liftOfIsOpenKer_eq`). When
`G` is also compact, homomorphisms into `TopologicalAbelianization G` can be constructed from
prescribed character pairings (`TauCeti.exists_hom_liftOfIsOpenKer_eq`), and continuity of a
homomorphism into `TopologicalAbelianization G` is detected one character at a time
(`MonoidHom.continuous_iff_forall_isOpen_ker_comp_topologicalAbelianization`).

## Main definitions and results

* `TopologicalAbelianization.liftOfIsOpenKer`, `TopologicalAbelianization.liftOfIsOpenKer_mk`, and
  `TopologicalAbelianization.isOpen_ker_liftOfIsOpenKer`: factorization of an open-kernel
  homomorphism `G →* A` through `TopologicalAbelianization G`.
* `TauCeti.mem_of_forall_liftOfIsOpenKer_eq_one` and `TauCeti.eq_of_forall_liftOfIsOpenKer_eq`:
  lifted open-kernel `ℚ/ℤ`-characters separate closed subgroups and points of
  `TopologicalAbelianization G` for nonarchimedean `G`.
* `TauCeti.exists_hom_liftOfIsOpenKer_eq`: existence of a homomorphism into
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

namespace TopologicalAbelianization

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommGroup A]

/-- A homomorphism `χ : G →* A` into a commutative group with open kernel factors through
`TopologicalAbelianization G`, since its kernel is closed and contains all commutators. -/
def liftOfIsOpenKer (χ : G →* A) (hχ : IsOpen (χ.ker : Set G)) :
    TopologicalAbelianization G →* A :=
  QuotientGroup.lift (commutator G).topologicalClosure χ <|
    (commutator G).topologicalClosure_minimal
      (Group.Abelianization.commutator_le_ker χ) (χ.ker.isClosed_of_isOpen hχ)

/-- On the class of `g : G`, `liftOfIsOpenKer χ hχ` evaluates to `χ g`. -/
@[simp]
theorem liftOfIsOpenKer_mk (χ : G →* A) (hχ : IsOpen (χ.ker : Set G)) (g : G) :
    liftOfIsOpenKer χ hχ (g : TopologicalAbelianization G) = χ g := by
  exact QuotientGroup.lift_mk _ _ _

/-- The lifted homomorphism `liftOfIsOpenKer χ hχ` has open kernel in
`TopologicalAbelianization G`. -/
theorem isOpen_ker_liftOfIsOpenKer (χ : G →* A) (hχ : IsOpen (χ.ker : Set G)) :
    IsOpen ((liftOfIsOpenKer χ hχ).ker : Set (TopologicalAbelianization G)) := by
  rw [isOpen_coinduced]
  exact hχ

end TopologicalAbelianization

namespace TauCeti

open TopologicalAbelianization

variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]

/-- In a nonarchimedean group `G`, an element `σ` of `TopologicalAbelianization G` lies in a
closed subgroup `H` as soon as it is killed by every lifted open-kernel `ℚ/ℤ`-character that kills
`H`. -/
theorem mem_of_forall_liftOfIsOpenKer_eq_one {H : Subgroup (TopologicalAbelianization G)}
    (hH : IsClosed (H : Set (TopologicalAbelianization G))) {σ : TopologicalAbelianization G}
    (hσ : ∀ (χ : G →* Multiplicative (AddCircle (1 : ℚ))) (hχ : IsOpen (χ.ker : Set G)),
      H ≤ (liftOfIsOpenKer χ hχ).ker → liftOfIsOpenKer χ hχ σ = 1) :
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
  have hHle : H ≤ (liftOfIsOpenKer χ hχ_open).ker := fun q hq ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact hχ_ker ((hker g).2 hq)
  exact hne (hσ χ hχ_open hHle)

/-- For a nonarchimedean group `G`, lifted open-kernel `ℚ/ℤ`-characters separate points of
`TopologicalAbelianization G`. -/
theorem eq_of_forall_liftOfIsOpenKer_eq {g g' : TopologicalAbelianization G}
    (h : ∀ (χ : G →* Multiplicative (AddCircle (1 : ℚ))) (hχ : IsOpen (χ.ker : Set G)),
      liftOfIsOpenKer χ hχ g = liftOfIsOpenKer χ hχ g') :
    g = g' := by
  have : IsClosed ((commutator G).topologicalClosure : Set G) :=
    Subgroup.isClosed_topologicalClosure _
  refine eq_of_div_eq_one (mem_bot.1
    (mem_of_forall_liftOfIsOpenKer_eq_one isClosed_singleton fun χ hχ _ ↦ ?_))
  rw [map_div, h χ hχ, div_self']

/-- **Existence of homomorphisms into `TopologicalAbelianization G` from character pairings.**
For a compact nonarchimedean group `G` (in particular, any profinite group), any homomorphism
`s : X →* (openKerHom G (Multiplicative (AddCircle (1 : ℚ))) →* Multiplicative (AddCircle (1 : ℚ)))`
is realized by a homomorphism `f : X →* TopologicalAbelianization G`. -/
theorem exists_hom_liftOfIsOpenKer_eq [CompactSpace G] {X : Type*} [Monoid X]
    (s : X →* (openKerHom G (Multiplicative (AddCircle (1 : ℚ))) →*
      Multiplicative (AddCircle (1 : ℚ)))) :
    ∃ f : X →* TopologicalAbelianization G,
      ∀ (χ : openKerHom G (Multiplicative (AddCircle (1 : ℚ)))) (x : X),
        liftOfIsOpenKer χ.val (mem_openKerHom.1 χ.property) (f x) = s x χ := by
  choose g hg using fun x : X ↦ exists_eval_eq (s x)
  have hone : ((g 1 : G) : TopologicalAbelianization G) = 1 :=
    eq_of_forall_liftOfIsOpenKer_eq fun χ hχ ↦ by
      let χ' : openKerHom G (Multiplicative (AddCircle (1 : ℚ))) := ⟨χ, mem_openKerHom.2 hχ⟩
      rw [liftOfIsOpenKer_mk, map_one]
      simpa [χ'] using hg 1 χ'
  have hmul (x y : X) :
      ((g (x * y) : G) : TopologicalAbelianization G) =
        (g x : TopologicalAbelianization G) * (g y : TopologicalAbelianization G) :=
    eq_of_forall_liftOfIsOpenKer_eq fun χ hχ ↦ by
      let χ' : openKerHom G (Multiplicative (AddCircle (1 : ℚ))) := ⟨χ, mem_openKerHom.2 hχ⟩
      have h1 := hg (x * y) χ'
      have h2 := hg x χ'
      have h3 := hg y χ'
      rw [map_mul, liftOfIsOpenKer_mk, liftOfIsOpenKer_mk, liftOfIsOpenKer_mk]
      simpa [χ', map_mul] using h1.trans (by rw [map_mul, MonoidHom.mul_apply, ← h2, ← h3])
  exact ⟨{ toFun := fun x ↦ (g x : TopologicalAbelianization G)
           map_one' := hone
           map_mul' := hmul },
    fun χ x ↦ hg x χ⟩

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
      ∀ (χ : G →* Multiplicative (AddCircle (1 : ℚ))) (hχ : IsOpen (χ.ker : Set G)),
        IsOpen (((TopologicalAbelianization.liftOfIsOpenKer χ hχ).comp f).ker : Set H) := by
  let _ : TopologicalSpace (Multiplicative (AddCircle (1 : ℚ))) := ⊥
  have _ : DiscreteTopology (Multiplicative (AddCircle (1 : ℚ))) := ⟨rfl⟩
  have h_emb : Topology.IsClosedEmbedding
      (fun (q : TopologicalAbelianization G)
          (χ : TauCeti.openKerHom G (Multiplicative (AddCircle (1 : ℚ)))) ↦
        TopologicalAbelianization.liftOfIsOpenKer χ.val (TauCeti.mem_openKerHom.1 χ.property) q) :=
    (continuous_pi fun (χ : TauCeti.openKerHom G (Multiplicative (AddCircle (1 : ℚ)))) ↦
      (TopologicalAbelianization.liftOfIsOpenKer χ.val
        (TauCeti.mem_openKerHom.1 χ.property)).continuous_of_isOpen_ker
        (TopologicalAbelianization.isOpen_ker_liftOfIsOpenKer χ.val
          (TauCeti.mem_openKerHom.1 χ.property))).isClosedEmbedding
      fun _ _ heq ↦ TauCeti.eq_of_forall_liftOfIsOpenKer_eq fun χ hχ ↦
        congrFun heq ⟨χ, TauCeti.mem_openKerHom.2 hχ⟩
  rw [h_emb.continuous_iff, continuous_pi_iff]
  refine ⟨fun h χ hχ ↦
      ((TopologicalAbelianization.liftOfIsOpenKer χ hχ).comp f).continuous_iff_isOpen_ker.1
        (h ⟨χ, TauCeti.mem_openKerHom.2 hχ⟩),
    fun h χ ↦
      ((TopologicalAbelianization.liftOfIsOpenKer χ.val
        (TauCeti.mem_openKerHom.1 χ.property)).comp f).continuous_of_isOpen_ker
        (h χ.val (TauCeti.mem_openKerHom.1 χ.property))⟩
