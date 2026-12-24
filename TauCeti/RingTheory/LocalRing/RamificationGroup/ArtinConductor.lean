/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RingTheory.LocalRing.RamificationGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Invariants

/-!
# Lower Artin and Swan conductors

Let a group `G` act by ring automorphisms on a local ring `S`, with lower ramification groups
`Gᵢ = TauCeti.IsLocalRing.ramificationGroup G S i`, and let `ρ` be a representation of `G` on `V`.
The **lower Artin conductor** and the **lower Swan conductor** of `ρ` are the rational sums

`a(ρ) = ∑_{i ≥ 0} (|Gᵢ| / |G₀|) · codim V^{Gᵢ}`, `Sw(ρ) = ∑_{i ≥ 1} (|Gᵢ| / |G₀|) · codim V^{Gᵢ}`,

with codimensions read as finranks of quotients by `Representation.invariants`. For a finite Galois
extension of complete discretely valued fields with perfect residue field, `G` its Galois group and
`S` the integers of the top field, these are the Artin and Swan conductors of a representation of
`G` (Serre, *Corps Locaux*, VI §2); the wild part `Sw(ρ)` is the term that the tame part
`codim V^{G₀}` misses.

Both sums truncate once `ρ` is trivial on some `Gₙ` (`lowerArtinConductor_eq_sum_range_of_le_ker`,
`lowerSwanConductor_eq_sum_range_of_le_ker`), which is automatic for a faithful action with finite
inertia on a Noetherian local ring (`exists_ramificationGroup_le_ker`). For finite inertia they are
related by `a(ρ) = Sw(ρ) + codim V^{G₀}` (`lowerArtinConductor_eq_lowerSwanConductor_add`); in the
tame case only the inertia term contributes (`lowerArtinConductor_eq_inertia_codimension_of_tame`).

## Main definitions

* `Representation.lowerArtinConductor`: the weighted sum over `i ≥ 0`.
* `Representation.lowerSwanConductor`: the weighted sum over `i ≥ 1`.

## Main results

* `Representation.lowerArtinConductor_eq_lowerSwanConductor_add`: the Artin conductor is the Swan
  conductor plus the codimension of the inertia invariants.
* `Representation.lowerArtinConductor_eq_zero_of_isTrivial`,
  `Representation.lowerSwanConductor_eq_zero_of_isTrivial`: the Artin conductor vanishes when
  inertia acts trivially, the Swan conductor when `G₁` does; for a finite-dimensional
  representation over a field, with finite inertia and trivial on some `Gₙ`, these are
  equivalences (`lowerArtinConductor_eq_zero_iff`, `lowerSwanConductor_eq_zero_iff`).
* `Representation.Equiv.lowerArtinConductor_eq`, `Representation.Equiv.lowerSwanConductor_eq`: both
  conductors depend only on the isomorphism class of the representation.
* `Representation.lowerArtinConductor_prod`, `Representation.lowerSwanConductor_prod`: both
  conductors are additive on direct sums of finite-dimensional representations over a field.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter VI, §2.
* D. Ulmer, *Conductors of `ℓ`-adic representations*, Proc. Amer. Math. Soc. 144 (2016), §4.
-/

public noncomputable section

namespace Representation

open TauCeti.IsLocalRing (ramificationGroup ramificationGroup_antitone
  finite_ramificationGroup_of_le exists_forall_ramificationGroup_eq_bot)

variable {G k V : Type*} [Group G] [CommRing k] [AddCommGroup V] [Module k V]
variable (ρ : Representation k G V) (S : Type*) [CommRing S] [IsLocalRing S] [MulSemiringAction G S]

/-- The lower Artin conductor of `ρ` for the action on `S` is the rational sum over the
nonnegative lower ramification indices, weighted by `|Gᵢ| / |G₀|`. For a finite-dimensional
representation over a field, each quotient finrank is the codimension of the `Gᵢ`-invariants.
The sum uses `finsum`, so it is zero by convention if the summands have infinite support.
See Serre, *Corps Locaux*, Chapter VI, §2. -/
def lowerArtinConductor : ℚ :=
  ∑ᶠ i : ℕ, (Nat.card (ramificationGroup G S i) : ℚ) / Nat.card (ramificationGroup G S 0) *
    Module.finrank k (V ⧸ invariants (ρ.comp (ramificationGroup G S i).subtype))

/-- The lower Swan conductor of `ρ` for the action on `S` is the rational sum over the positive
lower ramification indices `i + 1`, weighted by `|G_{i+1}| / |G₀|`: the lower Artin conductor
without its inertia term. Like `lowerArtinConductor`, it is zero by convention if the summands have
infinite support. See Serre, *Corps Locaux*, Chapter VI, §2. -/
def lowerSwanConductor : ℚ :=
  ∑ᶠ i : ℕ, (Nat.card (ramificationGroup G S (i + 1)) : ℚ) / Nat.card (ramificationGroup G S 0) *
    Module.finrank k (V ⧸ invariants (ρ.comp (ramificationGroup G S (i + 1)).subtype))

/-- The defining sum of the lower Artin conductor. Outside this module the body of
`lowerArtinConductor` is not exposed, so this is the interface for unfolding it. -/
theorem lowerArtinConductor_def : ρ.lowerArtinConductor S =
    ∑ᶠ i : ℕ, (Nat.card (ramificationGroup G S i) : ℚ) / Nat.card (ramificationGroup G S 0) *
      Module.finrank k (V ⧸ invariants (ρ.comp (ramificationGroup G S i).subtype)) :=
  (rfl)

/-- The defining sum of the lower Swan conductor. Outside this module the body of
`lowerSwanConductor` is not exposed, so this is the interface for unfolding it. -/
theorem lowerSwanConductor_def : ρ.lowerSwanConductor S =
    ∑ᶠ i : ℕ, (Nat.card (ramificationGroup G S (i + 1)) : ℚ) /
      Nat.card (ramificationGroup G S 0) *
        Module.finrank k (V ⧸ invariants (ρ.comp (ramificationGroup G S (i + 1)).subtype)) :=
  (rfl)

/-- The common summand of the lower Artin and Swan conductors at the integer index `i`. -/
private def conductorSummand (i : ℤ) : ℚ :=
  (Nat.card (ramificationGroup G S i) : ℚ) / Nat.card (ramificationGroup G S 0) *
    Module.finrank k (V ⧸ invariants (ρ.comp (ramificationGroup G S i).subtype))

private theorem lowerArtinConductor_eq_finsum :
    ρ.lowerArtinConductor S = ∑ᶠ i : ℕ, conductorSummand ρ S ((i : ℤ) + 0) := by
  simp only [add_zero]
  rfl

private theorem lowerSwanConductor_eq_finsum :
    ρ.lowerSwanConductor S = ∑ᶠ i : ℕ, conductorSummand ρ S ((i : ℤ) + 1) :=
  (rfl)

private theorem conductorSummand_nonneg (i : ℤ) : 0 ≤ conductorSummand ρ S i :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- Over a nontrivial coefficient ring, the summand vanishes where `ρ` is trivial on `Gᵢ`. -/
private theorem conductorSummand_eq_zero [Nontrivial k] {i : ℤ}
    (hi : ramificationGroup G S i ≤ ρ.ker) : conductorSummand ρ S i = 0 := by
  have : Representation.IsTrivial (ρ.comp (ramificationGroup G S i).subtype) :=
    ⟨fun g ↦ MonoidHom.mem_ker.mp (hi g.property)⟩
  rw [conductorSummand, Representation.invariants_eq_top, Module.finrank_zero_of_subsingleton,
    Nat.cast_zero, mul_zero]

/-- Over a nontrivial coefficient ring, a shifted family of summands truncates at any `n` with
`ρ` trivial on `Gₙ`. -/
private theorem finsum_conductorSummand_eq_sum_range [Nontrivial k] {m : ℤ} (hm : 0 ≤ m)
    {n : ℕ} (hn : ramificationGroup G S n ≤ ρ.ker) :
    ∑ᶠ i : ℕ, conductorSummand ρ S ((i : ℤ) + m) =
      ∑ i ∈ Finset.range n, conductorSummand ρ S ((i : ℤ) + m) := by
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ Finset.mem_range.mpr ?_
  by_contra h
  refine hi (conductorSummand_eq_zero ρ S ((ramificationGroup_antitone G S ?_).trans hn))
  omega

/-- A shifted family of summands vanishes if `ρ` is trivial on the first group it involves. Over
the zero coefficient ring every summand is nonzero, and the `finsum` vanishes by convention. -/
private theorem finsum_conductorSummand_eq_zero {m : ℤ} (hm : 0 ≤ m)
    (hker : ramificationGroup G S m ≤ ρ.ker) :
    ∑ᶠ i : ℕ, conductorSummand ρ S ((i : ℤ) + m) = 0 := by
  cases subsingleton_or_nontrivial k with
  | inl hk =>
    by_cases h : Finite (ramificationGroup G S 0)
    · refine finsum_of_infinite_support (Set.infinite_univ.mono fun i _ ↦ ?_)
      have : Finite (ramificationGroup G S ((i : ℤ) + m)) :=
        finite_ramificationGroup_of_le G S (i := 0) (by omega)
      simp only [Function.mem_support, conductorSummand, Module.finrank_subsingleton,
        Nat.cast_one, mul_one]
      exact div_ne_zero (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')
    · have : Infinite (ramificationGroup G S 0) := not_finite_iff_infinite.mp h
      refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
      rw [conductorSummand, Nat.card_eq_zero_of_infinite (α := ramificationGroup G S 0),
        Nat.cast_zero, div_zero, zero_mul]
  | inr hk =>
    exact finsum_eq_zero_of_forall_eq_zero fun i ↦ conductorSummand_eq_zero ρ S
      ((ramificationGroup_antitone G S (by omega)).trans hker)

/-- The lower Artin conductor is nonnegative. -/
theorem lowerArtinConductor_nonneg : 0 ≤ ρ.lowerArtinConductor S := by
  rw [lowerArtinConductor_eq_finsum]
  exact finsum_nonneg fun i ↦ conductorSummand_nonneg ρ S _

/-- The lower Swan conductor is nonnegative. -/
theorem lowerSwanConductor_nonneg : 0 ≤ ρ.lowerSwanConductor S := by
  rw [lowerSwanConductor_eq_finsum]
  exact finsum_nonneg fun i ↦ conductorSummand_nonneg ρ S _

/-- Over a nontrivial coefficient ring, if `ρ` is trivial on `Gₙ`, only lower ramification
indices strictly below `n` contribute to the lower Artin conductor. -/
theorem lowerArtinConductor_eq_sum_range_of_le_ker [Nontrivial k]
    {n : ℕ} (hn : ramificationGroup G S n ≤ ρ.ker) :
    ρ.lowerArtinConductor S = ∑ i ∈ Finset.range n,
      (Nat.card (ramificationGroup G S i) : ℚ) / Nat.card (ramificationGroup G S 0) *
        Module.finrank k (V ⧸ invariants (ρ.comp (ramificationGroup G S i).subtype)) := by
  rw [lowerArtinConductor_eq_finsum, finsum_conductorSummand_eq_sum_range ρ S le_rfl hn]
  simp only [add_zero]
  rfl

/-- Over a nontrivial coefficient ring, if `ρ` is trivial on `Gₙ`, the lower Swan conductor is
a finite sum over the indices `i + 1` with `i < n`. -/
theorem lowerSwanConductor_eq_sum_range_of_le_ker [Nontrivial k]
    {n : ℕ} (hn : ramificationGroup G S n ≤ ρ.ker) :
    ρ.lowerSwanConductor S = ∑ i ∈ Finset.range n,
      (Nat.card (ramificationGroup G S (i + 1)) : ℚ) / Nat.card (ramificationGroup G S 0) *
        Module.finrank k (V ⧸ invariants (ρ.comp (ramificationGroup G S (i + 1)).subtype)) :=
  (lowerSwanConductor_eq_finsum ρ S).trans
    (finsum_conductorSummand_eq_sum_range ρ S zero_le_one hn)

/-- For a faithful action on a Noetherian local ring with finite inertia, every representation is
trivial on some `Gₙ`, so that its lower Artin and Swan conductors are finite sums. -/
theorem exists_ramificationGroup_le_ker [IsNoetherianRing S] [FaithfulSMul G S]
    [Finite (ramificationGroup G S 0)] : ∃ n : ℕ, ramificationGroup G S n ≤ ρ.ker := by
  obtain ⟨N, hN⟩ := exists_forall_ramificationGroup_eq_bot G S
  exact ⟨N.toNat, by rw [hN _ (Int.self_le_toNat N)]; exact bot_le⟩

/-- **The Artin conductor is the Swan conductor plus the tame part.** If inertia is finite and
`ρ`, over a nontrivial coefficient ring, is trivial on some `Gₙ`, then the lower Artin conductor
is the lower Swan conductor plus the finrank of the quotient by the inertia invariants. -/
theorem lowerArtinConductor_eq_lowerSwanConductor_add [Nontrivial k]
    [Finite (ramificationGroup G S 0)] {n : ℕ} (hn : ramificationGroup G S n ≤ ρ.ker) :
    ρ.lowerArtinConductor S = ρ.lowerSwanConductor S +
      Module.finrank k (V ⧸ invariants (ρ.comp (ramificationGroup G S 0).subtype)) := by
  have hn' : ramificationGroup G S ((n + 1 : ℕ) : ℤ) ≤ ρ.ker :=
    (ramificationGroup_antitone G S (by omega)).trans hn
  have hcard : (Nat.card (ramificationGroup G S 0) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  rw [lowerArtinConductor_eq_finsum, finsum_conductorSummand_eq_sum_range ρ S le_rfl hn',
    Finset.sum_range_succ', lowerSwanConductor_eq_finsum,
    finsum_conductorSummand_eq_sum_range ρ S zero_le_one hn]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
  · rw [Nat.cast_succ, add_zero]
  · rw [Nat.cast_zero, add_zero, conductorSummand, div_self hcard, one_mul]

/-- The lower Artin conductor vanishes if the restriction of `ρ` to inertia is trivial. -/
@[simp]
theorem lowerArtinConductor_eq_zero_of_isTrivial
    [Representation.IsTrivial (ρ.comp (ramificationGroup G S 0).subtype)] :
    ρ.lowerArtinConductor S = 0 := by
  rw [lowerArtinConductor_eq_finsum]
  exact finsum_conductorSummand_eq_zero ρ S le_rfl fun g hg ↦
    MonoidHom.mem_ker.mpr (Representation.isTrivial_def
      (ρ.comp (ramificationGroup G S 0).subtype) ⟨g, hg⟩)

/-- The lower Swan conductor vanishes if the restriction of `ρ` to `G₁` is trivial. -/
@[simp]
theorem lowerSwanConductor_eq_zero_of_isTrivial
    [Representation.IsTrivial (ρ.comp (ramificationGroup G S 1).subtype)] :
    ρ.lowerSwanConductor S = 0 := by
  rw [lowerSwanConductor_eq_finsum]
  exact finsum_conductorSummand_eq_zero ρ S zero_le_one fun g hg ↦
    MonoidHom.mem_ker.mpr (Representation.isTrivial_def
      (ρ.comp (ramificationGroup G S 1).subtype) ⟨g, hg⟩)

/-- The lower Artin conductor of a representation on a subsingleton module vanishes. -/
@[simp]
theorem lowerArtinConductor_eq_zero_of_subsingleton [Subsingleton V] :
    ρ.lowerArtinConductor S = 0 :=
  have : Representation.IsTrivial (ρ.comp (ramificationGroup G S 0).subtype) :=
    ⟨fun _ ↦ Subsingleton.elim _ _⟩
  ρ.lowerArtinConductor_eq_zero_of_isTrivial S

/-- The lower Swan conductor of a representation on a subsingleton module vanishes. -/
@[simp]
theorem lowerSwanConductor_eq_zero_of_subsingleton [Subsingleton V] : ρ.lowerSwanConductor S = 0 :=
  have : Representation.IsTrivial (ρ.comp (ramificationGroup G S 1).subtype) :=
    ⟨fun _ ↦ Subsingleton.elim _ _⟩
  ρ.lowerSwanConductor_eq_zero_of_isTrivial S

/-- If inertia is finite and `ρ` over a nontrivial coefficient ring is trivial on `G₁`, its
lower Artin conductor is the finrank of the quotient by its inertia invariants.
Over the zero ring, Mathlib assigns finrank one to every module, so this formula does not
extend to that case. -/
theorem lowerArtinConductor_eq_inertia_codimension_of_tame
    [Nontrivial k] [Finite (ramificationGroup G S 0)]
    (htame : ramificationGroup G S 1 ≤ ρ.ker) :
    ρ.lowerArtinConductor S =
      Module.finrank k (V ⧸ invariants (ρ.comp (ramificationGroup G S 0).subtype)) := by
  have : Representation.IsTrivial (ρ.comp (ramificationGroup G S 1).subtype) :=
    ⟨fun g ↦ MonoidHom.mem_ker.mp (htame g.property)⟩
  rw [ρ.lowerArtinConductor_eq_lowerSwanConductor_add S (n := 1) (by exact_mod_cast htame),
    lowerSwanConductor_eq_zero_of_isTrivial, zero_add]

section Field

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : Representation k G V)

/-- For a finite-dimensional representation over a field, the quotient by the invariants of a
subgroup `H` has finrank zero exactly when `H` acts trivially. -/
private theorem finrank_quotient_invariants_eq_zero_iff (H : Subgroup G) :
    Module.finrank k (V ⧸ invariants (ρ.comp H.subtype)) = 0 ↔ H ≤ ρ.ker := by
  rw [Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff]
  refine ⟨fun h g hg ↦ MonoidHom.mem_ker.mpr (LinearMap.ext fun v ↦ ?_), fun h ↦ ?_⟩
  · have hv : v ∈ invariants (ρ.comp H.subtype) := h ▸ Submodule.mem_top
    exact hv ⟨g, hg⟩
  · ext v
    simp only [Submodule.mem_top, iff_true]
    intro g
    simp [MonoidHom.mem_ker.mp (h g.property)]

/-- **The Artin conductor vanishes exactly when inertia acts trivially**, for a
finite-dimensional representation over a field that is trivial on some `Gₙ`, with finite
inertia. -/
theorem lowerArtinConductor_eq_zero_iff [Finite (ramificationGroup G S 0)] {n : ℕ}
    (hn : ramificationGroup G S n ≤ ρ.ker) :
    ρ.lowerArtinConductor S = 0 ↔ ramificationGroup G S 0 ≤ ρ.ker := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [lowerArtinConductor_eq_lowerSwanConductor_add ρ S hn] at h
    have hsw := lowerSwanConductor_nonneg ρ S
    have hle : (Module.finrank k (V ⧸ invariants (ρ.comp (ramificationGroup G S 0).subtype)) :
        ℚ) ≤ 0 := by linarith
    rw [← finrank_quotient_invariants_eq_zero_iff]
    exact_mod_cast hle.antisymm (Nat.cast_nonneg _)
  · have : Representation.IsTrivial (ρ.comp (ramificationGroup G S 0).subtype) :=
      ⟨fun g ↦ MonoidHom.mem_ker.mp (h g.property)⟩
    exact lowerArtinConductor_eq_zero_of_isTrivial ρ S

/-- **The Swan conductor vanishes exactly when `G₁` acts trivially**, for a finite-dimensional
representation over a field that is trivial on some `Gₙ`, with finite inertia. -/
theorem lowerSwanConductor_eq_zero_iff [Finite (ramificationGroup G S 0)] {n : ℕ}
    (hn : ramificationGroup G S n ≤ ρ.ker) :
    ρ.lowerSwanConductor S = 0 ↔ ramificationGroup G S 1 ≤ ρ.ker := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hn' : ramificationGroup G S ((n + 1 : ℕ) : ℤ) ≤ ρ.ker :=
      (ramificationGroup_antitone G S (by omega)).trans hn
    rw [lowerSwanConductor_eq_finsum, finsum_conductorSummand_eq_sum_range ρ S zero_le_one hn',
      Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ conductorSummand_nonneg ρ S _] at h
    have h0 := h 0 (Finset.mem_range.mpr n.succ_pos)
    have : Finite (ramificationGroup G S 1) := finite_ramificationGroup_of_le G S zero_le_one
    rw [Nat.cast_zero, zero_add, conductorSummand, mul_eq_zero, div_eq_zero_iff] at h0
    rcases h0 with (h0 | h0) | h0
    · exact absurd h0 (by exact_mod_cast Nat.card_pos.ne')
    · exact absurd h0 (by exact_mod_cast Nat.card_pos.ne')
    · exact (finrank_quotient_invariants_eq_zero_iff ρ _).mp (by exact_mod_cast h0)
  · have : Representation.IsTrivial (ρ.comp (ramificationGroup G S 1).subtype) :=
      ⟨fun g ↦ MonoidHom.mem_ker.mp (h g.property)⟩
    exact lowerSwanConductor_eq_zero_of_isTrivial ρ S

variable {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  (σ : Representation k G W)

/-- The codimension of the invariants of a subgroup is additive on direct sums. -/
private theorem finrank_quotient_invariants_prod (H : Subgroup G) :
    Module.finrank k ((V × W) ⧸ invariants ((ρ.prod σ).comp H.subtype)) =
      Module.finrank k (V ⧸ invariants (ρ.comp H.subtype)) +
        Module.finrank k (W ⧸ invariants (σ.comp H.subtype)) := by
  set A := invariants (ρ.comp H.subtype)
  set B := invariants (σ.comp H.subtype)
  have hker : LinearMap.ker (A.mkQ.prodMap B.mkQ) = A.prod B := by
    rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ]
  rw [prod_comp, invariants_prod, ← hker,
    (LinearMap.quotKerEquivOfSurjective _
      ((Submodule.mkQ_surjective A).prodMap (Submodule.mkQ_surjective B))).finrank_eq,
    Module.finrank_prod]

omit [FiniteDimensional k V] [FiniteDimensional k W] in
/-- A direct sum is trivial on a subgroup on which both summands are trivial. -/
private theorem le_ker_prod {H : Subgroup G} (hρ : H ≤ ρ.ker) (hσ : H ≤ σ.ker) :
    H ≤ (ρ.prod σ).ker := fun g hg ↦ MonoidHom.mem_ker.mpr <| LinearMap.ext fun x ↦ by
  simp [MonoidHom.mem_ker.mp (hρ hg), MonoidHom.mem_ker.mp (hσ hg)]

/-- **The lower Artin conductor is additive on direct sums** of finite-dimensional
representations over a field that are trivial on a common `Gₙ`. -/
theorem lowerArtinConductor_prod {n : ℕ} (hρ : ramificationGroup G S n ≤ ρ.ker)
    (hσ : ramificationGroup G S n ≤ σ.ker) :
    (ρ.prod σ).lowerArtinConductor S = ρ.lowerArtinConductor S + σ.lowerArtinConductor S := by
  simp only [lowerArtinConductor_eq_finsum,
    finsum_conductorSummand_eq_sum_range _ S le_rfl (le_ker_prod ρ σ hρ hσ),
    finsum_conductorSummand_eq_sum_range _ S le_rfl hρ,
    finsum_conductorSummand_eq_sum_range _ S le_rfl hσ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [conductorSummand, finrank_quotient_invariants_prod, Nat.cast_add, mul_add]

/-- **The lower Swan conductor is additive on direct sums** of finite-dimensional
representations over a field that are trivial on a common `Gₙ`. -/
theorem lowerSwanConductor_prod {n : ℕ} (hρ : ramificationGroup G S n ≤ ρ.ker)
    (hσ : ramificationGroup G S n ≤ σ.ker) :
    (ρ.prod σ).lowerSwanConductor S = ρ.lowerSwanConductor S + σ.lowerSwanConductor S := by
  simp only [lowerSwanConductor_eq_finsum,
    finsum_conductorSummand_eq_sum_range _ S zero_le_one (le_ker_prod ρ σ hρ hσ),
    finsum_conductorSummand_eq_sum_range _ S zero_le_one hρ,
    finsum_conductorSummand_eq_sum_range _ S zero_le_one hσ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [conductorSummand, finrank_quotient_invariants_prod, Nat.cast_add, mul_add]

end Field

namespace Equiv

variable {ρ} {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k G W}

/-- Equivalent representations have quotients by the invariants of a subgroup of equal
finrank. -/
private theorem finrank_quotient_invariants_eq (φ : ρ.Equiv σ) (H : Subgroup G) :
    Module.finrank k (V ⧸ invariants (ρ.comp H.subtype)) =
      Module.finrank k (W ⧸ invariants (σ.comp H.subtype)) := by
  refine (Submodule.Quotient.equiv _ _ (φ.res H.subtype).toLinearEquiv ?_).finrank_eq
  ext w
  rw [Submodule.mem_map_equiv, ← (φ.res H.subtype).apply_mem_invariants_iff]
  exact iff_of_eq (congrArg (· ∈ _) ((φ.res H.subtype).toLinearEquiv.apply_symm_apply w))

/-- **The lower Artin conductor depends only on the isomorphism class** of the representation. -/
theorem lowerArtinConductor_eq (φ : ρ.Equiv σ) :
    ρ.lowerArtinConductor S = σ.lowerArtinConductor S := by
  simp only [lowerArtinConductor, φ.finrank_quotient_invariants_eq]

/-- **The lower Swan conductor depends only on the isomorphism class** of the representation. -/
theorem lowerSwanConductor_eq (φ : ρ.Equiv σ) :
    ρ.lowerSwanConductor S = σ.lowerSwanConductor S := by
  simp only [lowerSwanConductor, φ.finrank_quotient_invariants_eq]

end Equiv

end Representation
