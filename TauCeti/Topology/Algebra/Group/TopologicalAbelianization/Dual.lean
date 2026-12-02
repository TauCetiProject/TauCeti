/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import TauCeti.Topology.Algebra.Group.OpenKerHom

import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Open-kernel `ℚ/ℤ`-characters of the topological abelianization

For a topological group `G`, any homomorphism `χ : G →* A` into a commutative group `A` with
closed kernel factors uniquely through `TopologicalAbelianization G`
(`TopologicalAbelianization.liftOfIsClosedKer`, `liftOfIsClosedKer_mk`,
`liftOfIsClosedKer_comp_mk'`, `liftOfIsClosedKer_unique`). When `χ` has open kernel, the lifted
homomorphism also has open kernel (`TopologicalAbelianization.isOpen_ker_liftOfIsClosedKer`), and
this packages into `TauCeti.openKerHom.lift` on bundled elements of `TauCeti.openKerHom G A`.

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

* `TopologicalAbelianization.liftOfIsClosedKer`, `liftOfIsClosedKer_mk`,
  `liftOfIsClosedKer_comp_mk'`, `liftOfIsClosedKer_unique`, and
  `isOpen_ker_liftOfIsClosedKer`: factorization of a closed-kernel homomorphism `G →* A` through
  `TopologicalAbelianization G`, and openness of its kernel when `χ` has open kernel.
* `TauCeti.openKerHom.lift`, `TauCeti.openKerHom.lift_mk`, and
  `TauCeti.openKerHom.isOpen_ker_lift`: the lifted homomorphism for a bundled `χ : openKerHom G A`.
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

namespace TopologicalAbelianization

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommGroup A]

/-- A homomorphism `χ : G →* A` into a commutative group with closed kernel factors through
`TopologicalAbelianization G`, since its kernel contains the closure of the commutator subgroup. -/
def liftOfIsClosedKer (χ : G →* A) (hχ : IsClosed (χ.ker : Set G)) :
    TopologicalAbelianization G →* A :=
  QuotientGroup.lift (commutator G).topologicalClosure χ <|
    (commutator G).topologicalClosure_minimal (Group.Abelianization.commutator_le_ker χ) hχ

/-- On the class of `g : G`, `liftOfIsClosedKer χ hχ` evaluates to `χ g`. -/
@[simp]
theorem liftOfIsClosedKer_mk (χ : G →* A) (hχ : IsClosed (χ.ker : Set G)) (g : G) :
    liftOfIsClosedKer χ hχ (g : TopologicalAbelianization G) = χ g := by
  exact QuotientGroup.lift_mk _ _ _

/-- Composing `liftOfIsClosedKer χ hχ` with the quotient projection recovers `χ`. -/
@[simp]
theorem liftOfIsClosedKer_comp_mk' (χ : G →* A) (hχ : IsClosed (χ.ker : Set G)) :
    (liftOfIsClosedKer χ hχ).comp (QuotientGroup.mk' (commutator G).topologicalClosure) = χ := by
  ext g
  exact liftOfIsClosedKer_mk χ hχ g

/-- A homomorphism out of `TopologicalAbelianization G` agreeing with `χ` on classes equals
`liftOfIsClosedKer χ hχ`. -/
theorem liftOfIsClosedKer_unique (χ : G →* A) (hχ : IsClosed (χ.ker : Set G))
    (φ : TopologicalAbelianization G →* A)
    (hφ : ∀ g : G, φ (g : TopologicalAbelianization G) = χ g) :
    φ = liftOfIsClosedKer χ hχ := by
  ext g
  exact (hφ g).trans (liftOfIsClosedKer_mk χ hχ g).symm

/-- If `χ : G →* A` has open kernel, then `liftOfIsClosedKer` also has open kernel in
`TopologicalAbelianization G`. -/
theorem isOpen_ker_liftOfIsClosedKer (χ : G →* A) (hχ : IsOpen (χ.ker : Set G)) :
    IsOpen ((liftOfIsClosedKer χ (χ.ker.isClosed_of_isOpen hχ)).ker :
      Set (TopologicalAbelianization G)) := by
  rw [isOpen_coinduced]
  have hpre : ((↑) : G → TopologicalAbelianization G) ⁻¹'
      ((liftOfIsClosedKer χ (χ.ker.isClosed_of_isOpen hχ)).ker :
        Set (TopologicalAbelianization G)) = (χ.ker : Set G) := by
    ext g
    simp [liftOfIsClosedKer_mk]
  exact hpre.symm ▸ hχ

end TopologicalAbelianization

namespace TauCeti

open TopologicalAbelianization

/-- The factorization of a bundled open-kernel homomorphism `χ : openKerHom G A` through
`TopologicalAbelianization G`. -/
def openKerHom.lift {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup A] (χ : openKerHom G A) : TopologicalAbelianization G →* A :=
  liftOfIsClosedKer χ.val (χ.val.ker.isClosed_of_isOpen (mem_openKerHom.1 χ.property))

/-- On the class of `g : G`, `openKerHom.lift χ` evaluates to `χ.val g`. -/
@[simp]
theorem openKerHom.lift_mk {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup A] (χ : openKerHom G A) (g : G) :
    openKerHom.lift χ (g : TopologicalAbelianization G) = χ.val g :=
  liftOfIsClosedKer_mk _ _ g

/-- The lifted homomorphism `openKerHom.lift χ` has open kernel in `TopologicalAbelianization G`. -/
theorem openKerHom.isOpen_ker_lift {G A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup A] (χ : openKerHom G A) :
    IsOpen ((openKerHom.lift χ).ker : Set (TopologicalAbelianization G)) :=
  isOpen_ker_liftOfIsClosedKer χ.val (mem_openKerHom.1 χ.property)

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
    exact hχ_ker ((hker g).2 hq)
  exact hne (hσ χ' hHle)

/-- For a nonarchimedean group `G`, lifted open-kernel `ℚ/ℤ`-characters separate points of
`TopologicalAbelianization G`. -/
theorem eq_of_forall_openKerHom_lift_eq {g g' : TopologicalAbelianization G}
    (h : ∀ χ : openKerHom G (Multiplicative (AddCircle (1 : ℚ))),
      openKerHom.lift χ g = openKerHom.lift χ g') :
    g = g' := by
  have : IsClosed ((commutator G).topologicalClosure : Set G) :=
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
    eq_of_forall_openKerHom_lift_eq fun χ ↦ by
      rw [openKerHom.lift_mk, map_one, hg 1 χ, map_one, MonoidHom.one_apply]
  have hmul (x y : X) :
      ((g (x * y) : G) : TopologicalAbelianization G) =
        (g x : TopologicalAbelianization G) * (g y : TopologicalAbelianization G) :=
    eq_of_forall_openKerHom_lift_eq fun χ ↦ by
      rw [map_mul, openKerHom.lift_mk, openKerHom.lift_mk, openKerHom.lift_mk]
      rw [hg (x * y) χ, hg x χ, hg y χ, map_mul, MonoidHom.mul_apply]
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
