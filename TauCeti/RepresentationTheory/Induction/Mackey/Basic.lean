/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.InvPreimage
public import TauCeti.GroupTheory.DoubleCoset.Finite
public import TauCeti.GroupTheory.TransversalWord
public import TauCeti.RepresentationTheory.Induction.Character
public import TauCeti.RepresentationTheory.Induction.Conjugate
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.GroupTheory.GroupAction.Quotient.Basic

/-!
# The Mackey decomposition formula

Let `H` and `K` be subgroups of a group `G`, with `H` of finite index.  Restricting to `K` a
representation induced from `H` decomposes as a sum indexed by the double cosets `K \ G / H`: the
summand attached to a representative `s` is the conjugate `{}^s A`, a representation of `sHs⁻¹`,
restricted to the Mackey subgroup `K ⊓ sHs⁻¹` and induced back up to `K`.

This file proves that decomposition on characters, and on the class functions underneath them.
The combinatorial spine is `TauCeti.mackeyQuotientEquiv`: the left cosets `G ⧸ H` are the disjoint
union, over the double cosets `K \ G / H`, of the `K`-orbits, and the orbit of `sH` is a copy of
`K ⧸ (K ⊓ sHs⁻¹)` because `K ⊓ sHs⁻¹` is the stabilizer of `sH`
(`TauCeti.stabilizer_eq_mackeySubgroup_subgroupOf`).  Sorting the induced-character sum
`TauCeti.character_indFDRep_sum_quotient` along that bijection is the whole proof: the coset
`u s H` contributes `χ(s⁻¹ u⁻¹ x u s)` exactly when `u⁻¹ x u` lies in the Mackey subgroup, which is
the summand of the induced class function on `K`.

Counting the same bijection instead of summing over it gives the classical index formula
`[G : H] = ∑_{KsH} [K : K ⊓ sHs⁻¹]` (`TauCeti.index_eq_sum_relIndex_mackeySubgroup`), the
dimension shadow of the decomposition.

The summands are built from the fixed representatives `Quotient.out`:
no representative-independent summand is asserted, only that a different representative gives a
conjugate Mackey subgroup (`TauCeti.mackeySubgroup_conj`).  The splitting
`TauCeti.mackeyQuotientEquiv` itself accepts any choice of representatives.

## Main definitions

* `TauCeti.mackeyCoset`: the injection `K ⧸ (K ⊓ sHs⁻¹) → G ⧸ H`, `u ↦ u s H`, whose image is the
  `K`-orbit of `sH`.
* `TauCeti.mackeyQuotientEquiv`: the resulting bijection
  `(Σ KsH ∈ K \ G / H, K ⧸ (K ⊓ sHs⁻¹)) ≃ G ⧸ H`.
* `Subgroup.mackeyLeftTransversal`: the left transversal of `H` adapted to that bijection, whose
  representative of the coset with coordinates `(KsH, u)` is `t(u) * s` for chosen left
  transversals `t` of the Mackey subgroups in `K`.
* `TauCeti.mackeyToH`: the homomorphism `K ⊓ sHs⁻¹ → H`, `y ↦ s⁻¹ y s`, along which the Mackey
  summand pulls a representation of `H` back to the Mackey subgroup.
* `TauCeti.mackeyClassFun`: the conjugated function `y ↦ f (s⁻¹ y s)` on the Mackey subgroup; it is
  a class function as soon as `f` is one, and inducing it up to `K` gives the character of the
  Mackey summand when `f` is a character.
* `TauCeti.mackeyClassFunction`: the same conjugated class function, bundled as an element of
  `TauCeti.ClassFunction`.
* `TauCeti.mackeySummand`: the Mackey summand `Ind_{K ⊓ sHs⁻¹}^K Res ({}^s A)` as an `FDRep k K`.

## Main statements

* `TauCeti.mem_invCosetPreimage_range_mackeyCoset_iff`: the preimage of the `K`-orbit of `sH` under
  `g ↦ g⁻¹ H` is the double coset `H s⁻¹ K`.
* `TauCeti.iUnion_range_mackeyCoset`: the `K`-orbits of representatives of `K \ G / H` cover
  `G ⧸ H`.
* `TauCeti.index_eq_sum_relIndex_mackeySubgroup`: `[G : H] = ∑_{KsH} [K : K ⊓ sHs⁻¹]`.
* `TauCeti.mackeyClassFun_mem_classFunction`: the conjugate of a class function is one.
* `Subgroup.indClassFun_mackey`: the Mackey decomposition for induced class functions.
* `Subgroup.comap_subtype_indClassFunction_mackey`: the same decomposition as an identity of
  bundled class functions.
* `TauCeti.character_resFDRep_indFDRep_mackey`: the Mackey decomposition for the character of
  `Res_K (Ind_H^G A)`.

## Implementation notes

The formulas summed over `K \ G / H` are stated with `H` of finite index and **no finiteness
hypothesis on `G` or `K`**: that is all the induced class function needs, it makes `K \ G / H`
finite (`TauCeti.finite_doubleCosetQuotient`) and the Mackey subgroup of finite index in `K`
(`TauCeti.instIsFiniteRelIndexMackeySubgroup`), and it is the hypothesis the induced-character
formula carries.  An individual summand needs less: `TauCeti.mackeySummand` and its companions
assume only `[(mackeySubgroup s H K).IsFiniteRelIndex K]`, the finiteness that inducing from the
Mackey subgroup up to `K` actually uses.

The Mackey subgroup `K ⊓ sHs⁻¹` is a subgroup of `G`; inducing from it up to `K` means inducing
along the subtype of `(K ⊓ sHs⁻¹).subgroupOf K : Subgroup ↥K`, so that is the subgroup the sums
below are indexed by.  `TauCeti.mackeyToH` absorbs the passage back and forth, and
`TauCeti.mackeySummand_eq_indFDRep_res_conjFDRep` records that the summand really is the
restriction of the conjugate representation.

Only the character form is proved here; the isomorphism of representations
`Res_K (Ind_H^G A) ≅ ⨁_{KsH} Ind_{K ⊓ sHs⁻¹}^K Res ({}^s A)` refining it is
`Rep.mackeyDecomposition`, in
`TauCeti.RepresentationTheory.Induction.Mackey.Decomposition`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Chapter 7.3.
* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 5.
-/

public section

open scoped Pointwise

namespace TauCeti

universe u

section Coset

variable {G : Type*} [Group G]

/-- The left cosets of `H` in the double coset `KsH`, indexed by the Mackey subgroup:
`u (K ⊓ sHs⁻¹) ↦ u s H`.  It is well defined because `K ⊓ sHs⁻¹` is the stabilizer of `sH` for the
translation action of `K` on `G ⧸ H` (`TauCeti.stabilizer_eq_mackeySubgroup_subgroupOf`). -/
def mackeyCoset (s : G) (H K : Subgroup G) :
    K ⧸ (mackeySubgroup s H K).subgroupOf K → G ⧸ H :=
  Quotient.map' (fun u : K => (u : G) * s) fun u v huv => by
    have hmem := (mem_mackeySubgroup_iff.mp
      (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp huv))).2
    have heq : ((u : G) * s)⁻¹ * ((v : G) * s) = s⁻¹ * ((u⁻¹ * v : K) : G) * s := by
      push_cast
      group
    rw [QuotientGroup.leftRel_apply, heq]
    exact hmem

@[simp]
theorem mackeyCoset_mk (s : G) (H K : Subgroup G) (u : K) :
    mackeyCoset s H K (QuotientGroup.mk u) = QuotientGroup.mk ((u : G) * s) :=
  (rfl)

/-- `TauCeti.mackeyCoset` evaluated at the chosen representative of a coset. -/
theorem mackeyCoset_out (s : G) (H K : Subgroup G)
    (u : K ⧸ (mackeySubgroup s H K).subgroupOf K) :
    mackeyCoset s H K u = QuotientGroup.mk ((u.out : G) * s) := by
  rw [← mackeyCoset_mk s H K u.out, QuotientGroup.out_eq']

/-- `TauCeti.mackeyCoset` is `K`-equivariant for the translation actions of `K` on
`K ⧸ (K ⊓ sHs⁻¹)` and on `G ⧸ H`. -/
theorem mackeyCoset_smul (s : G) (H K : Subgroup G) (k : K)
    (u : K ⧸ (mackeySubgroup s H K).subgroupOf K) :
    mackeyCoset s H K (k • u) = (k : G) • mackeyCoset s H K u := by
  induction u using QuotientGroup.induction_on with
  | H u =>
    rw [MulAction.Quotient.smul_mk, mackeyCoset_mk, mackeyCoset_mk, MulAction.Quotient.smul_mk,
      smul_eq_mul, smul_eq_mul, Subgroup.coe_mul, mul_assoc]

/-- `TauCeti.mackeyCoset` is injective: `K ⊓ sHs⁻¹` is the whole stabilizer of `sH` in `K`. -/
theorem mackeyCoset_injective (s : G) (H K : Subgroup G) :
    Function.Injective (mackeyCoset s H K) := by
  intro u v
  induction u using QuotientGroup.induction_on with | H u =>
  induction v using QuotientGroup.induction_on with | H v =>
  intro h
  rw [mackeyCoset_mk, mackeyCoset_mk, QuotientGroup.eq] at h
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff]
  exact ⟨SetLike.coe_mem _, by simpa [mul_assoc] using h⟩

/-- If the `K`-orbits of `sH` and `s'H` in `G ⧸ H` share a point, then `s` and `s'` lie in the same
double coset: orbits attached to different double cosets are disjoint. -/
theorem doubleCosetMk_eq_of_mem_range_mackeyCoset {s s' : G} {H K : Subgroup G} {t : G ⧸ H}
    (h : t ∈ Set.range (mackeyCoset s H K)) (h' : t ∈ Set.range (mackeyCoset s' H K)) :
    DoubleCoset.mk K H s = DoubleCoset.mk K H s' := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, hv⟩ := h'
  induction u using QuotientGroup.induction_on with | H u =>
  induction v using QuotientGroup.induction_on with | H v =>
  rw [eq_comm, mackeyCoset_mk, mackeyCoset_mk, QuotientGroup.eq] at hv
  exact DoubleCoset.eq.mpr ⟨(v : G)⁻¹ * u, K.mul_mem (K.inv_mem v.property) u.property, _, hv,
    by group⟩

/-- The preimage under `g ↦ g⁻¹ H` of the orbit of `sH` under `K` is the double coset `H s⁻¹ K`. -/
theorem mem_invCosetPreimage_range_mackeyCoset_iff {s : G} {H K : Subgroup G} {x : G} :
    x ∈ H.invCosetPreimage (Set.range (mackeyCoset s H K)) ↔
      ∃ (h : H) (k : K), h * s⁻¹ * k = x := by
  have h := DoubleCoset.inv_mem_doubleCoset_inv_iff (Γ₁ := H) (Γ₂ := K) (g := s⁻¹) (x := x)
  rw [inv_inv] at h
  rw [Subgroup.mem_invCosetPreimage, range_eq_orbit (mackeyCoset_smul s H K), mackeyCoset_mk,
    Subgroup.coe_one, one_mul, ← mem_doubleCoset_iff_mk_mem_orbit, h, DoubleCoset.mem_doubleCoset]
  simp [eq_comm]

/-- The preimage under `g ↦ g⁻¹ H` of the orbit of `sH` under `K` contains `s⁻¹ k` for `k ∈ K`. -/
theorem inv_mul_mem_invCosetPreimage_range_mackeyCoset (s : G) (H : Subgroup G) {K : Subgroup G}
    (k : K) : s⁻¹ * (k : G) ∈ H.invCosetPreimage (Set.range (mackeyCoset s H K)) :=
  mem_invCosetPreimage_range_mackeyCoset_iff.2 ⟨1, k, by simp⟩

/-- The map `(D, u) ↦ mackeyCoset (r D) H K u` behind `TauCeti.mackeyQuotientEquiv` is injective:
equal values force the same double coset, and then the same coset of the Mackey subgroup. -/
private theorem mackeyCoset_sigma_injective (H K : Subgroup G)
    (r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D) :
    Function.Injective (fun p : (Σ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        K ⧸ (mackeySubgroup (r D) H K).subgroupOf K) => mackeyCoset (r p.1) H K p.2) := by
  rintro ⟨D, u⟩ ⟨D', v⟩ hp
  -- The two representatives lie in one double coset, so the double cosets agree.
  obtain rfl : D = D' := by
    simpa only [hr] using doubleCosetMk_eq_of_mem_range_mackeyCoset ⟨u, rfl⟩ ⟨v, hp.symm⟩
  -- With one representative fixed, the two cosets of the Mackey subgroup agree.
  exact congrArg _ (mackeyCoset_injective (r D) H K hp)

/-- The map `(D, u) ↦ mackeyCoset (r D) H K u` behind `TauCeti.mackeyQuotientEquiv` is surjective:
a coset `tH` is hit from the double coset of `t`. -/
private theorem mackeyCoset_sigma_surjective (H K : Subgroup G)
    (r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D) :
    Function.Surjective (fun p : (Σ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        K ⧸ (mackeySubgroup (r D) H K).subgroupOf K) => mackeyCoset (r p.1) H K p.2) := by
  intro t
  obtain ⟨a, ha, b, hb, hab⟩ :=
    DoubleCoset.eq.mp (hr (DoubleCoset.mk K H t.out))
  refine ⟨⟨DoubleCoset.mk K H t.out, QuotientGroup.mk ⟨a, ha⟩⟩, ?_⟩
  simp only [mackeyCoset_mk]
  conv_rhs => rw [← QuotientGroup.out_eq' t]
  rw [QuotientGroup.eq]
  -- `t.out = a * s * b` with `b ∈ H`, so the two cosets differ by `b`.
  have hrw : (a * r (DoubleCoset.mk K H t.out))⁻¹ * t.out = b :=
    (congrArg (fun z => (a * r (DoubleCoset.mk K H t.out))⁻¹ * z) hab).trans (by group)
  rw [hrw]
  exact hb

/-- **The double-coset splitting of `G ⧸ H`.**  Sorting the left cosets of `H` by the double coset
they lie in, `G ⧸ H` is the disjoint union over `K \ G / H` of the `K`-orbits, and the orbit of
`sH` is a copy of `K ⧸ (K ⊓ sHs⁻¹)`.

This is the combinatorial content of the Mackey decomposition.  The representatives are any choice
`r D ∈ D` of one element in each double coset; `Quotient.out` with `DoubleCoset.out_eq'` is the
canonical one. -/
noncomputable def mackeyQuotientEquiv (H K : Subgroup G)
    (r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D) :
    (Σ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        K ⧸ (mackeySubgroup (r D) H K).subgroupOf K) ≃ G ⧸ H :=
  Equiv.ofBijective (fun p => mackeyCoset (r p.1) H K p.2)
    ⟨mackeyCoset_sigma_injective H K r hr, mackeyCoset_sigma_surjective H K r hr⟩

@[simp]
theorem mackeyQuotientEquiv_apply (H K : Subgroup G)
    (r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D)
    (p : Σ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        K ⧸ (mackeySubgroup (r D) H K).subgroupOf K) :
    mackeyQuotientEquiv H K r hr p = mackeyCoset (r p.1) H K p.2 :=
  (rfl)

/-- The orbits of `K` through the cosets `sH`, for `s` in a set of representatives of the double
cosets `K \ G / H`, cover `G ⧸ H`. -/
theorem iUnion_range_mackeyCoset (H K : Subgroup G)
    (r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D) :
    ⋃ D, Set.range (mackeyCoset (r D) H K) = Set.univ :=
  Set.eq_univ_of_forall fun t ↦ by
    obtain ⟨⟨D, u⟩, rfl⟩ := (mackeyQuotientEquiv H K r hr).surjective t
    exact Set.mem_iUnion.2 ⟨D, u, (mackeyQuotientEquiv_apply H K r hr ⟨D, u⟩).symm⟩

/-- `TauCeti.mackeyQuotientEquiv` is `K`-equivariant: translation by `k ∈ K` keeps the double coset
of an index and translates its coset of the Mackey subgroup. -/
theorem smul_mackeyQuotientEquiv (H K : Subgroup G)
    (r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D)
    (k : K) (D : DoubleCoset.Quotient (K : Set G) (H : Set G))
    (u : K ⧸ (mackeySubgroup (r D) H K).subgroupOf K) :
    (k : G) • mackeyQuotientEquiv H K r hr ⟨D, u⟩ = mackeyQuotientEquiv H K r hr ⟨D, k • u⟩ := by
  rw [mackeyQuotientEquiv_apply, mackeyQuotientEquiv_apply, mackeyCoset_smul]

/-- **The left transversal adapted to the double cosets `K \ G / H`.**  Given representatives
`r D` of the double cosets and, for each of them, a left transversal `t D` of the Mackey subgroup
`K ⊓ (r D) H (r D)⁻¹` in `K`, the coset of `H` with Mackey coordinates `(D, u)` along
`TauCeti.mackeyQuotientEquiv` is represented by `t_D(u) * r D`
(`Subgroup.leftTransversalRep_mackeyLeftTransversal`). -/
noncomputable def _root_.Subgroup.mackeyLeftTransversal (H K : Subgroup G)
    (r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D)
    (t : ∀ D, ((mackeySubgroup (r D) H K).subgroupOf K).LeftTransversal) :
    H.LeftTransversal :=
  ⟨Set.range fun q ↦
      let p := (mackeyQuotientEquiv H K r hr).symm q
      ((Subgroup.leftTransversalRep ((mackeySubgroup (r p.1) H K).subgroupOf K) (t p.1) p.2 : K) :
        G) * r p.1,
    Subgroup.isComplement_range_left fun q ↦ by
      rw [← mackeyCoset_mk, Subgroup.leftTransversalRep_mk]
      exact (mackeyQuotientEquiv H K r hr).apply_symm_apply q⟩

/-- The representative of the Mackey-adapted transversal at the coset with Mackey coordinates
`(D, u)`, which is `TauCeti.mackeyCoset (r D) H K u`, is `t_D(u) * r D`. -/
@[simp]
theorem _root_.Subgroup.leftTransversalRep_mackeyLeftTransversal (H K : Subgroup G)
    (r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D)
    (t : ∀ D, ((mackeySubgroup (r D) H K).subgroupOf K).LeftTransversal)
    (D : DoubleCoset.Quotient (K : Set G) (H : Set G))
    (u : K ⧸ (mackeySubgroup (r D) H K).subgroupOf K) :
    Subgroup.leftTransversalRep H (Subgroup.mackeyLeftTransversal H K r hr t)
        (mackeyCoset (r D) H K u) =
      ((Subgroup.leftTransversalRep ((mackeySubgroup (r D) H K).subgroupOf K) (t D) u : K) : G) *
        r D := by
  have hq : mackeyCoset (r D) H K u = QuotientGroup.mk
      (((Subgroup.leftTransversalRep ((mackeySubgroup (r D) H K).subgroupOf K) (t D) u : K) :
        G) * r D) := by
    rw [← mackeyCoset_mk, Subgroup.leftTransversalRep_mk]
  rw [hq, Subgroup.leftTransversalRep_mk_of_mem]
  exact ⟨mackeyQuotientEquiv H K r hr ⟨D, u⟩,
    congrArg (fun p : Σ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        K ⧸ (mackeySubgroup (r D) H K).subgroupOf K ↦
      ((Subgroup.leftTransversalRep ((mackeySubgroup (r p.1) H K).subgroupOf K) (t p.1) p.2 :
        K) : G) * r p.1) ((mackeyQuotientEquiv H K r hr).symm_apply_apply ⟨D, u⟩)⟩

/-- **Sorting a sum over `G ⧸ H` by double cosets.**  Along `TauCeti.mackeyQuotientEquiv`, a sum
over the left cosets `G ⧸ H` is the sum over the double cosets `K \ G / H` of the sums over the
`K`-orbits `K ⧸ (K ⊓ sHs⁻¹)`. -/
theorem sum_mackeyQuotientEquiv {A : Type*} [AddCommMonoid A] (H K : Subgroup G)
    (r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D)
    [Fintype (G ⧸ H)] [Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G))]
    [∀ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
      Fintype (K ⧸ (mackeySubgroup (r D) H K).subgroupOf K)]
    (F : G ⧸ H → A) :
    ∑ q : G ⧸ H, F q =
      ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        ∑ u : K ⧸ (mackeySubgroup (r D) H K).subgroupOf K,
          F (mackeyQuotientEquiv H K r hr ⟨D, u⟩) := by
  rw [← (mackeyQuotientEquiv H K r hr).sum_comp F, Fintype.sum_sigma]

/-- **The double-coset index formula** `[G : H] = ∑_{KsH ∈ K \ G / H} [K : K ⊓ sHs⁻¹]`, obtained by
counting `TauCeti.mackeyQuotientEquiv`, for any choice `r D ∈ D` of representatives of the double
cosets.  It is the dimension shadow of the Mackey decomposition: applying
`TauCeti.character_resFDRep_indFDRep_mackey` at the identity recovers it, multiplied by
`finrank k A`. -/
theorem index_eq_sum_relIndex_mackeySubgroup (H K : Subgroup G) [H.FiniteIndex]
    (r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D) :
    H.index =
      letI := Fintype.ofFinite (DoubleCoset.Quotient (K : Set G) (H : Set G))
      ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        (mackeySubgroup (r D) H K).relIndex K := by
  classical
  let := Fintype.ofFinite (DoubleCoset.Quotient (K : Set G) (H : Set G))
  let (D : DoubleCoset.Quotient (K : Set G) (H : Set G)) :
      Fintype (K ⧸ (mackeySubgroup (r D) H K).subgroupOf K) := Fintype.ofFinite _
  calc H.index
      = Nat.card (G ⧸ H) := H.index_eq_card
    _ = Nat.card (Σ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
          K ⧸ (mackeySubgroup (r D) H K).subgroupOf K) :=
        (Nat.card_congr (mackeyQuotientEquiv H K r hr)).symm
    _ = Fintype.card (Σ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
          K ⧸ (mackeySubgroup (r D) H K).subgroupOf K) := Nat.card_eq_fintype_card
    _ = ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
          Fintype.card (K ⧸ (mackeySubgroup (r D) H K).subgroupOf K) := Fintype.card_sigma
    _ = ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
          (mackeySubgroup (r D) H K).relIndex K :=
        Finset.sum_congr rfl fun D _ => by
          rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

variable (s : G) (H K : Subgroup G)

/-- The homomorphism `K ⊓ sHs⁻¹ → H`, `y ↦ s⁻¹ y s`, along which the Mackey summand pulls a
representation of `H` back to the Mackey subgroup: the Mackey subgroup sits inside `sHs⁻¹`
(`TauCeti.mackeyToConjH`) and `TauCeti.conjSubgroupEquiv` carries `sHs⁻¹` back to `H`.

Its source is `(K ⊓ sHs⁻¹).subgroupOf K`, the Mackey subgroup read as a subgroup of `K`, since
that is the subgroup the Mackey summand is induced along. -/
def mackeyToH : ((mackeySubgroup s H K).subgroupOf K) →* H :=
  ((conjSubgroupEquiv s H).toMonoidHom.comp (mackeyToConjH s H K)).comp
    (Subgroup.subgroupOfEquivOfLe mackeySubgroup_le_right).toMonoidHom

@[simp]
theorem coe_mackeyToH_apply (y : (mackeySubgroup s H K).subgroupOf K) :
    (mackeyToH s H K y : G) = s⁻¹ * ((y : K) : G) * s := by
  simp [mackeyToH]

end Coset

section ClassFun

variable {k : Type*} [Semiring k] {G : Type*} [Group G] {H K : Subgroup G}

/-- The function on the Mackey subgroup obtained from an arbitrary function `f` on `H` by
conjugating: `y ↦ f (s⁻¹ y s)`, that is, the pullback of `f` along `TauCeti.mackeyToH`.

It is a class function whenever `f` is one (`TauCeti.mackeyClassFun_mem_classFunction`), and when
`f` is the character of a representation `A` its induction to `K` is the character of the Mackey
summand attached to `s` (`TauCeti.character_mackeySummand`); nothing is assumed of `f` here. -/
def mackeyClassFun (s : G) (H K : Subgroup G) (f : H → k) :
    ((mackeySubgroup s H K).subgroupOf K) → k :=
  f ∘ mackeyToH s H K

omit [Semiring k] in
@[simp]
theorem mackeyClassFun_apply (s : G) (H K : Subgroup G) (f : H → k)
    (y : (mackeySubgroup s H K).subgroupOf K) :
    mackeyClassFun s H K f y = f (mackeyToH s H K y) :=
  (rfl)

/-- Conjugating a class function on `H` gives a class function on the Mackey subgroup: it is the
pullback of `f` along the homomorphism `TauCeti.mackeyToH`. -/
theorem mackeyClassFun_mem_classFunction (s : G) (H K : Subgroup G) {f : H → k}
    (hf : f ∈ ClassFunction k H) :
    mackeyClassFun s H K f ∈ ClassFunction k ((mackeySubgroup s H K).subgroupOf K) :=
  ClassFunction.mem_iff.mpr fun y c => by
    rw [mackeyClassFun_apply, mackeyClassFun_apply, map_mul, map_mul, map_inv]
    exact ClassFunction.mem_iff.mp hf _ _

/-- The conjugated class function `TauCeti.mackeyClassFun` on the Mackey subgroup, bundled as an
element of `TauCeti.ClassFunction`. -/
def mackeyClassFunction (s : G) (H K : Subgroup G) (f : ClassFunction k H) :
    ClassFunction k ((mackeySubgroup s H K).subgroupOf K) :=
  ⟨mackeyClassFun s H K f.val, mackeyClassFun_mem_classFunction s H K f.property⟩

@[simp]
theorem mackeyClassFunction_coe (s : G) (H K : Subgroup G) (f : ClassFunction k H) :
    (mackeyClassFunction s H K f).val = mackeyClassFun s H K f.val :=
  (rfl)

/-- **The Mackey subgroup sees the induced summand.**  The summand of the class function induced
from `H` to `G`, taken at the representative `u s` and at an element of `K`, is the summand of the
class function induced from the Mackey subgroup to `K`, taken at the representative `u`.

This single identity is where the conjugation `s⁻¹ (·) s` enters the Mackey decomposition.  It is
private: it speaks about the individual representatives that `Subgroup.indClassFun_mackey` sums
over, and that sum is the interface. -/
private theorem indTerm_mackeyClassFun (s : G) (H K : Subgroup G) (f : H → k) (x u : K) :
    Function.indTerm f (x : G) ((u : G) * s) = Function.indTerm (mackeyClassFun s H K f) x u := by
  classical
  have hconj : ((u : G) * s)⁻¹ * (x : G) * ((u : G) * s)
      = s⁻¹ * ((u⁻¹ * x * u : K) : G) * s := by
    push_cast
    group
  have hiff : ((u : G) * s)⁻¹ * (x : G) * ((u : G) * s) ∈ H ↔
      u⁻¹ * x * u ∈ (mackeySubgroup s H K).subgroupOf K := by
    rw [hconj, Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff]
    exact ⟨fun h => ⟨SetLike.coe_mem _, h⟩, fun h => h.2⟩
  rw [Function.indTerm_apply, Function.indTerm_apply]
  by_cases hmem : ((u : G) * s)⁻¹ * (x : G) * ((u : G) * s) ∈ H
  · rw [dite_eq_left hmem, dite_eq_left (hiff.mp hmem), mackeyClassFun_apply]
    exact congrArg f (Subtype.ext (by rw [coe_mackeyToH_apply]; exact hconj))
  · rw [dite_eq_right hmem, dite_eq_right fun h => hmem (hiff.mpr h)]

/-- **The Mackey decomposition formula for class functions.**  For a class function `f` on a
finite-index subgroup `H` and an element `x` of a subgroup `K`, the induced class function
`Ind_H^G f` evaluated at `x` is the sum, over the double cosets `K \ G / H`, of the class functions
induced to `K` from the Mackey subgroups.

The character form is `TauCeti.character_resFDRep_indFDRep_mackey`. -/
theorem _root_.Subgroup.indClassFun_mackey (H : Subgroup G) {K : Subgroup G}
    [H.FiniteIndex] {f : H → k} (hf : f ∈ ClassFunction k H) (x : K) :
    Subgroup.indClassFun H f (x : G) =
      letI := Fintype.ofFinite (DoubleCoset.Quotient (K : Set G) (H : Set G))
      ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        Subgroup.indClassFun ((mackeySubgroup D.out H K).subgroupOf K)
          (mackeyClassFun D.out H K f) x := by
  classical
  let := Fintype.ofFinite (DoubleCoset.Quotient (K : Set G) (H : Set G))
  let := Fintype.ofFinite (G ⧸ H)
  let (D : DoubleCoset.Quotient (K : Set G) (H : Set G)) :
      Fintype (K ⧸ (mackeySubgroup D.out H K).subgroupOf K) := Fintype.ofFinite _
  calc Subgroup.indClassFun H f (x : G)
      = ∑ t : G ⧸ H, Function.indTerm f (x : G) t.out := by
        rw [Subgroup.indClassFun_apply]
        exact Finset.sum_congr rfl fun t _ => (Function.indTerm_apply _ _ _).symm
    _ = ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
          ∑ u : K ⧸ (mackeySubgroup D.out H K).subgroupOf K,
            Function.indTerm f (x : G) ((u.out : G) * D.out) := by
        rw [sum_mackeyQuotientEquiv H K Quotient.out DoubleCoset.out_eq']
        refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun u _ => ?_
        -- The two representatives `(Φ ⟨D, u⟩).out` and `u.out * D.out` span one coset of `H`.
        refine Function.indTerm_eq_of_mk_eq f hf _ _ _ ?_
        rw [QuotientGroup.out_eq']
        exact (mackeyQuotientEquiv_apply H K _ _ ⟨D, u⟩).trans (mackeyCoset_out _ _ _ _)
    _ = ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
          ∑ u : K ⧸ (mackeySubgroup D.out H K).subgroupOf K,
            Function.indTerm (mackeyClassFun D.out H K f) x u.out :=
        Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun u _ =>
          indTerm_mackeyClassFun _ _ _ _ _ _
    _ = ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
          Subgroup.indClassFun ((mackeySubgroup D.out H K).subgroupOf K)
            (mackeyClassFun D.out H K f) x :=
        Finset.sum_congr rfl fun D _ => by
          rw [Subgroup.indClassFun_apply]
          exact Finset.sum_congr rfl fun u _ => Function.indTerm_apply _ _ _

/-- **The Mackey decomposition of a restricted induced class function.**  Restricting to `K` a
class function induced from `H` gives the sum, over the double cosets `K \ G / H`, of the class
functions induced to `K` from the Mackey subgroups.

This is `Subgroup.indClassFun_mackey` rewritten as an identity of bundled class functions, which is
the form the character pairing consumes. -/
theorem _root_.Subgroup.comap_subtype_indClassFunction_mackey (K : Subgroup G) {H : Subgroup G}
    [H.FiniteIndex]
    (f : ClassFunction k H) :
    ClassFunction.comap K.subtype (Subgroup.indClassFunction H f) =
      letI := Fintype.ofFinite (DoubleCoset.Quotient (K : Set G) (H : Set G))
      ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        Subgroup.indClassFunction ((mackeySubgroup D.out H K).subgroupOf K)
          (mackeyClassFunction D.out H K f) := by
  let := Fintype.ofFinite (DoubleCoset.Quotient (K : Set G) (H : Set G))
  refine Subtype.ext (funext fun x => ?_)
  rw [ClassFunction.comap_apply, Subgroup.indClassFunction_apply, Subgroup.coe_subtype]
  simp only [Submodule.coe_sum, Finset.sum_apply, Subgroup.indClassFunction_apply,
    mackeyClassFunction_coe]
  exact H.indClassFun_mackey f.property x

end ClassFun

section Character

variable {k G : Type u} [Field k] [Group G] {H K : Subgroup G}

/-- **The Mackey summand** attached to a representative `s` of a double coset in `K \ G / H`: the
conjugate representation `{}^s A` of `sHs⁻¹`, restricted to the Mackey subgroup `K ⊓ sHs⁻¹` and
induced back up to `K`.

The restriction and the conjugation are packaged into the single homomorphism
`TauCeti.mackeyToH`; `TauCeti.mackeySummand_eq_indFDRep_res_conjFDRep` unfolds it into the two
steps.

Only the Mackey subgroup is assumed of finite index in `K`, which is what inducing up to `K`
uses; `H` of finite index in `G` gives that for every `s`
(`TauCeti.instIsFiniteRelIndexMackeySubgroup`). -/
noncomputable def mackeySummand (s : G) [(mackeySubgroup s H K).IsFiniteRelIndex K]
    (A : FDRep k H) : FDRep k K :=
  indFDRep ((Action.res (FGModuleCat k) (mackeyToH s H K)).obj A)

/-- The Mackey summand is what its name says: restrict the conjugate representation `{}^s A` along
the inclusion of the Mackey subgroup into `sHs⁻¹`, then induce up to `K`.  The remaining
restriction is along the identification of `K ⊓ sHs⁻¹` with its copy inside `K`. -/
theorem mackeySummand_eq_indFDRep_res_conjFDRep (s : G)
    [(mackeySubgroup s H K).IsFiniteRelIndex K] (A : FDRep k H) :
    mackeySummand (K := K) s A =
      indFDRep ((Action.res (FGModuleCat k)
          (Subgroup.subgroupOfEquivOfLe
            (mackeySubgroup_le_right (s := s) (H := H) (K := K))).toMonoidHom).obj
        ((Action.res (FGModuleCat k) (mackeyToConjH s H K)).obj (conjFDRep s A))) := by
  -- `mackeyToH` is a composite of three homomorphisms; `MonoidHom.actionRes_comp` splits its
  -- restriction
  -- into the corresponding three restrictions, the outer two of which are the ones stated.
  simp only [mackeySummand, mackeyToH, MonoidHom.actionRes_comp, CategoryTheory.Functor.comp_obj,
    MulEquiv.toMonoidHom_eq_coe, res_obj_eq_conjFDRep]

/-- The character of the representation the Mackey summand is induced from: pulling `A` back along
`TauCeti.mackeyToH` conjugates its character, `y ↦ χ_A (s⁻¹ y s)`.  Naming this identification
keeps `Action.res` out of the character computations below. -/
@[simp]
theorem character_res_mackeyToH (s : G) (A : FDRep k H) :
    FDRep.character ((Action.res (FGModuleCat k) (mackeyToH s H K)).obj A) =
      mackeyClassFun s H K A.character := by
  funext y
  rw [mackeyClassFun_apply, FDRep.character, FDRep.character]
  congr 1

/-- The character of a Mackey summand is the induced class function of the conjugated character. -/
@[simp]
theorem character_mackeySummand (s : G) [(mackeySubgroup s H K).IsFiniteRelIndex K]
    (A : FDRep k H) (x : K) :
    (mackeySummand (K := K) s A).character x =
      Subgroup.indClassFun ((mackeySubgroup s H K).subgroupOf K)
        (mackeyClassFun s H K A.character) x := by
  rw [mackeySummand, ← Subgroup.indClassFun_ofFDRep_character, character_res_mackeyToH]

/-- **The Mackey decomposition formula, character form.**  For a finite-dimensional representation
`A` of a finite-index subgroup `H` and an element `x` of a subgroup `K`, the character of
`Res_K (Ind_H^G A)` at `x` is the sum, over the double cosets `K \ G / H`, of the characters of
the Mackey summands.

The character of `Ind_H^G A` at `x : K`, read on `G`, is
the same number: `FDRep.character_actionRes` is a `simp` lemma rewriting the left-hand side into
it. -/
theorem character_resFDRep_indFDRep_mackey [H.FiniteIndex] (A : FDRep k H) (x : K) :
    (Subgroup.resFDRep K (indFDRep A)).character x =
      letI := Fintype.ofFinite (DoubleCoset.Quotient (K : Set G) (H : Set G))
      ∑ D : DoubleCoset.Quotient (K : Set G) (H : Set G),
        (mackeySummand (K := K) D.out A).character x := by
  let := Fintype.ofFinite (DoubleCoset.Quotient (K : Set G) (H : Set G))
  rw [FDRep.character_actionRes]
  simp only [character_mackeySummand]
  rw [← Subgroup.indClassFun_ofFDRep_character]
  exact H.indClassFun_mackey (ClassFunction.mem_iff.mpr A.char_conj) x

end Character

end TauCeti
