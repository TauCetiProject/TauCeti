/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Group.PowIterate
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.Localization.Module
import TauCeti.Algebra.Module.Submodule.RestrictScalars
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import TauCeti.LinearAlgebra.Basis.LeftInverse
import TauCeti.LinearAlgebra.LinearIndependent.Quotient.SMul
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.RingTheory.Ideal.Operations.LinearMap

/-!
# Crystal bases for families of operators

Let `V` be a vector space over a field `K`, with families of operators `Fₖ`, `Eₖ` and of subspaces
`P_μ`. Let `O` be a local ring with maximal ideal `𝔪` and fraction field `K`. A *crystal
basis* of `V` is a free `O`-submodule `L` that spans `V` over `K`, is the sum of its intersections
with the `P_μ` and is stable under the operators, together with a set `B ⊆ L` of members of the
`P_μ` whose classes form a basis of `L / 𝔪 L`, such that the operators map `B` to `B ∪ {0}` modulo
`𝔪 L`, and `Fₖ b ≡ b'` if and only if `Eₖ b' ≡ b`.

For an integrable module over a quantized enveloping algebra, with its weight spaces `P_μ`, this
gives two notions. Kashiwara's operators and the ring `O` of rational functions regular at `v = 0`
give Kashiwara's crystal bases. Lusztig's operators and the ring of rational functions regular at
`v = ∞` give Lusztig's bases at infinity. The negative half of the algebra, which is not an
integrable module, has crystal bases for the operators defined by its own string decompositions.

## Main definitions

* `TauCeti.IsCrystalBasis`: crystal bases.
* `TauCeti.IsCrystalBasis.residueBasis`: the basis of `L / 𝔪 L` given by the classes of `B`.

## Main results

* `TauCeti.IsCrystalBasis.comp_index`: restriction to fewer operators.
* `TauCeti.IsCrystalBasis.symm`: the definition is symmetric in the `Fₖ` and `Eₖ`.
* `TauCeti.IsCrystalBasis.linearIndependent`: `B` is linearly independent over `K`.
* `TauCeti.IsCrystalBasis.F_sub_mem_iff_of_sub_mem`,
  `TauCeti.IsCrystalBasis.E_sub_mem_iff_of_sub_mem`: the congruences `Fₖ x ≡ y` and `Eₖ x ≡ y`
  modulo `𝔪 L` depend only on the classes of `x` and `y`.
* `TauCeti.IsCrystalBasis.pow_F_mem_iff_of_sub_mem`,
  `TauCeti.IsCrystalBasis.pow_E_mem_iff_of_sub_mem`: whether a power of an operator maps a vector
  into `𝔪 L` depends only on the class of the vector modulo `𝔪 L`.
* `TauCeti.IsCrystalBasis.list_prod_F_mem_or_exists`,
  `TauCeti.IsCrystalBasis.list_prod_E_mem_or_exists`: a word in the `Fₖ`, or in the `Eₖ`, maps a
  member of `B` into `𝔪 L` or to a member of `B` modulo `𝔪 L`.
* `TauCeti.IsCrystalBasis.mem_maximalIdeal_of_E_sum_mem`,
  `TauCeti.IsCrystalBasis.mem_maximalIdeal_of_F_sum_mem`: if an operator maps a linear combination
  of members of `B` into `𝔪 L`, then the members that it does not map into `𝔪 L` have coefficients
  in `𝔪`.
* `TauCeti.IsCrystalBasis.subset_of_le_span_sup`: no proper subset of `B` generates `L` modulo
  `𝔪 L`.
* `TauCeti.IsCrystalBasis.index_eq_of_sub_mem`: if the `P_μ` are independent, then members of `P_μ`
  and `P_ν` that agree modulo `𝔪 L` and are nonzero modulo `𝔪 L` have `μ = ν`.
* `TauCeti.IsCrystalBasis.of_congr`: the set `B` can be replaced by other representatives in the
  `P_μ` of the same classes modulo `𝔪 L`.
* `TauCeti.IsCrystalBasis.map`: transport along a linear equivalence that intertwines the operators.
* `Module.Basis.isCrystalBasis`: a criterion for a `K`-basis and its `O`-span.
* `TauCeti.IsCrystalBasis.of_map_basis_eq_or_eq_zero`: if part of a `K`-basis that is a crystal
  basis maps to `0` in a quotient and the other members to a basis, then the latter is a crystal
  basis of the quotient.
* `TauCeti.IsCrystalBasis.of_map_basis_eq`: if part of such a `K`-basis is a basis of a stable
  subspace, then it is a crystal basis of the subspace.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), §3.1.
* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  27.1.2, 27.1.4.
-/

public section

open Module IsLocalRing

namespace TauCeti

variable {κ X K O V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [CommRing O] [IsLocalRing O] [Algebra O K] [Module O V] [IsScalarTower O K V]

/-- **Crystal bases.** Let `Fₖ`, `Eₖ` be operators on a `K`-vector space `V` and `P_μ` subspaces of
`V`, and let `O` be a local ring with maximal ideal `𝔪`. The pair `(L, B)` is a crystal basis of `V`
if

* `K` is the fraction field of `O`;
* `L` is a free `O`-submodule of `V` that spans `V` over `K` and is the sum of its intersections
  with the `P_μ`;
* `B ⊆ L` is a set of members of the `P_μ` whose classes form a basis of `L / 𝔪 L`;
* `L` is stable under every `Fₖ` and `Eₖ`, and modulo `𝔪 L` these map each `b ∈ B` to `0` or to a
  member of `B`;
* for `b, b' ∈ B`, `Fₖ b ≡ b'` if and only if `Eₖ b' ≡ b`.

The first two conditions say that `L` is a lattice in `V`: `V = K ⊗[O] L`. That the classes of `B`
form a basis of `L / 𝔪 L` is stated in `V`, by the fields `le_span_sup` and
`mem_maximalIdeal_of_sum_mem`. To obtain these fields from a basis of the quotient, use
`Submodule.top_le_span_mk_smul_top_iff` and `Submodule.linearIndependent_mk_smul_top_iff`.
-/
structure IsCrystalBasis (F E : κ → End K V) (P : X → Submodule K V)
    (L : Submodule O V) (B : Set V) : Prop where
  isFractionRing : IsFractionRing O K
  free : Module.Free O L
  span_eq_top : Submodule.span K (L : Set V) = ⊤
  le_iSup : L ≤ ⨆ μ, L ⊓ (P μ).restrictScalars O
  F_mem : ∀ k, ∀ x ∈ L, F k x ∈ L
  E_mem : ∀ k, ∀ x ∈ L, E k x ∈ L
  subset : B ⊆ L
  exists_mem : ∀ b ∈ B, ∃ μ, b ∈ P μ
  le_span_sup : L ≤ Submodule.span O B ⊔ maximalIdeal O • L
  mem_maximalIdeal_of_sum_mem : ∀ c : B →₀ O, (c.sum fun b a => a • (b : V)) ∈ maximalIdeal O • L →
    ∀ b, c b ∈ maximalIdeal O
  F_mem_or_exists : ∀ k, ∀ b ∈ B, F k b ∈ maximalIdeal O • L ∨
    ∃ b' ∈ B, F k b - b' ∈ maximalIdeal O • L
  E_mem_or_exists : ∀ k, ∀ b ∈ B, E k b ∈ maximalIdeal O • L ∨
    ∃ b' ∈ B, E k b - b' ∈ maximalIdeal O • L
  F_sub_mem_iff : ∀ k, ∀ b ∈ B, ∀ b' ∈ B,
    F k b - b' ∈ maximalIdeal O • L ↔ E k b' - b ∈ maximalIdeal O • L

namespace IsCrystalBasis

variable {F E : κ → End K V} {P : X → Submodule K V} {L : Submodule O V} {B : Set V}

/-- Restriction to fewer operators: reindexing along any map. -/
theorem comp_index (h : IsCrystalBasis F E P L B) {κ' : Type*} (g : κ' → κ) :
    IsCrystalBasis (fun k => F (g k)) (fun k => E (g k)) P L B where
  __ := h
  F_mem k := h.F_mem (g k)
  E_mem k := h.E_mem (g k)
  F_mem_or_exists k := h.F_mem_or_exists (g k)
  E_mem_or_exists k := h.E_mem_or_exists (g k)
  F_sub_mem_iff k := h.F_sub_mem_iff (g k)

/-! ### The basis of `L / 𝔪 L` -/

/-- The classes of the members of `B` form a basis of `L / 𝔪 L` over the residue field. -/
noncomputable def residueBasis (h : IsCrystalBasis F E P L B) :
    Basis B (O ⧸ maximalIdeal O) (L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) :=
  Basis.mk
    ((Submodule.linearIndependent_mk_smul_top_iff fun b : B => h.subset b.property).mpr
      h.mem_maximalIdeal_of_sum_mem)
    ((Submodule.top_le_span_mk_smul_top_iff fun b : B => h.subset b.property).mpr
      (by simpa only [Subtype.range_coe] using h.le_span_sup))

/-- The member of `residueBasis` at `b ∈ B` is the class of `b` modulo `𝔪 L`. -/
@[simp]
theorem residueBasis_apply (h : IsCrystalBasis F E P L B) (b : B) :
    h.residueBasis b = Submodule.Quotient.mk ⟨b, h.subset b.property⟩ :=
  Basis.mk_apply _ _ b

/-! ### Independence modulo `𝔪 L` -/

/-- Members of `B` are nonzero modulo `𝔪 L`. -/
theorem notMem_smul (h : IsCrystalBasis F E P L B) {b : V} (hb : b ∈ B) :
    b ∉ maximalIdeal O • L :=
  fun hbL => h.residueBasis.ne_zero ⟨b, hb⟩ <| by
    rwa [residueBasis_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff]

/-- Members of `B` that agree modulo `𝔪 L` are equal. -/
theorem eq_of_sub_mem_smul (h : IsCrystalBasis F E P L B) {b b' : V} (hb : b ∈ B)
    (hb' : b' ∈ B) (hs : b - b' ∈ maximalIdeal O • L) : b = b' :=
  congrArg Subtype.val <| h.residueBasis.injective (a₁ := ⟨b, hb⟩) (a₂ := ⟨b', hb'⟩) <| by
    rwa [residueBasis_apply, residueBasis_apply, Submodule.Quotient.eq, Submodule.mem_smul_top_iff]

/-- A local ring over which there is a crystal basis is a domain, as it lies in its fraction
field. -/
theorem isDomain (h : IsCrystalBasis F E P L B) : IsDomain O :=
  have := h.isFractionRing
  Function.Injective.isDomain (algebraMap O K) (IsFractionRing.injective O K)

/-- The members of a crystal basis are linearly independent over the fraction field. -/
theorem linearIndependent (h : IsCrystalBasis F E P L B) :
    LinearIndependent K ((↑) : B → V) := by
  have := h.isFractionRing
  have := h.free
  have hO : LinearIndependent O fun b : B => (⟨b, h.subset b.property⟩ : L) :=
    .of_mk_smul_top (by
      simpa only [← residueBasis_apply h] using h.residueBasis.linearIndependent)
  exact (LinearIndependent.iff_fractionRing O K).mp (hO.map' L.subtype L.ker_subtype)

/-- The definition is symmetric in the two families of operators. -/
protected theorem symm (h : IsCrystalBasis F E P L B) : IsCrystalBasis E F P L B where
  __ := h
  F_mem := h.E_mem
  E_mem := h.F_mem
  F_mem_or_exists := h.E_mem_or_exists
  E_mem_or_exists := h.F_mem_or_exists
  F_sub_mem_iff k b hb b' hb' := (h.F_sub_mem_iff k b' hb' b hb).symm

/-! ### The submodule `𝔪 L` -/

/-- `𝔪 L` is stable under `Fₖ`. -/
theorem F_mem_smul (h : IsCrystalBasis F E P L B) (k : κ) {x : V}
    (hx : x ∈ maximalIdeal O • L) : F k x ∈ maximalIdeal O • L :=
  Submodule.map_mem_smul (h.F_mem k) hx

/-- `𝔪 L` is stable under `Eₖ`. -/
theorem E_mem_smul (h : IsCrystalBasis F E P L B) (k : κ) {x : V}
    (hx : x ∈ maximalIdeal O • L) : E k x ∈ maximalIdeal O • L :=
  h.symm.F_mem_smul k hx

/-- The congruence `Fₖ x ≡ y` modulo `𝔪 L` depends only on the classes of `x` and `y`. -/
theorem F_sub_mem_iff_of_sub_mem (h : IsCrystalBasis F E P L B) (k : κ) {x x' y y' : V}
    (hx : x - x' ∈ maximalIdeal O • L) (hy : y - y' ∈ maximalIdeal O • L) :
    F k x - y ∈ maximalIdeal O • L ↔ F k x' - y' ∈ maximalIdeal O • L := by
  have hF : F k x - F k x' ∈ maximalIdeal O • L := by
    simpa only [map_sub] using h.F_mem_smul k hx
  rw [← Submodule.Quotient.eq, ← Submodule.Quotient.eq, (Submodule.Quotient.eq _).mpr hF,
    (Submodule.Quotient.eq _).mpr hy]

/-- The congruence `Eₖ x ≡ y` modulo `𝔪 L` depends only on the classes of `x` and `y`. -/
theorem E_sub_mem_iff_of_sub_mem (h : IsCrystalBasis F E P L B) (k : κ) {x x' y y' : V}
    (hx : x - x' ∈ maximalIdeal O • L) (hy : y - y' ∈ maximalIdeal O • L) :
    E k x - y ∈ maximalIdeal O • L ↔ E k x' - y' ∈ maximalIdeal O • L :=
  h.symm.F_sub_mem_iff_of_sub_mem k hx hy

/-- If `x ≡ y` modulo `𝔪 L`, then `Fₖʲ x ∈ 𝔪 L` exactly when `Fₖʲ y ∈ 𝔪 L`. -/
theorem pow_F_mem_iff_of_sub_mem (h : IsCrystalBasis F E P L B) (k : κ) {x y : V}
    (hxy : x - y ∈ maximalIdeal O • L) (j : ℕ) :
    (F k ^ j) x ∈ maximalIdeal O • L ↔ (F k ^ j) y ∈ maximalIdeal O • L := by
  have hj : (F k ^ j) x - (F k ^ j) y ∈ maximalIdeal O • L := by
    rw [← map_sub, pow_apply_eq_iterate]
    exact Set.MapsTo.iterate (s := ((maximalIdeal O • L : Submodule O V) : Set V))
      (fun _ => h.F_mem_smul k) j hxy
  exact ⟨fun hx => by simpa using sub_mem hx hj, fun hy => by simpa using add_mem hj hy⟩

/-- If `x ≡ y` modulo `𝔪 L`, then `Eₖʲ x ∈ 𝔪 L` exactly when `Eₖʲ y ∈ 𝔪 L`. -/
theorem pow_E_mem_iff_of_sub_mem (h : IsCrystalBasis F E P L B) (k : κ) {x y : V}
    (hxy : x - y ∈ maximalIdeal O • L) (j : ℕ) :
    (E k ^ j) x ∈ maximalIdeal O • L ↔ (E k ^ j) y ∈ maximalIdeal O • L :=
  h.symm.pow_F_mem_iff_of_sub_mem k hxy j

/-- A word in the `Fₖ` maps a member of a crystal basis into `𝔪 L` or to a member modulo `𝔪 L`. -/
theorem list_prod_F_mem_or_exists (h : IsCrystalBasis F E P L B) {u : V} (hu : u ∈ B)
    (w : List κ) :
    (w.map F).prod u ∈ maximalIdeal O • L ∨
      ∃ b ∈ B, (w.map F).prod u - b ∈ maximalIdeal O • L := by
  induction w with
  | nil => exact .inr ⟨u, hu, by simp⟩
  | cons k w ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    obtain hw | ⟨b, hb, hw⟩ := ih
    · exact .inl (h.F_mem_smul k hw)
    · refine (h.F_mem_or_exists k b hb).imp (fun hz => ?_) fun ⟨b', hb', hbb'⟩ =>
        ⟨b', hb', (h.F_sub_mem_iff_of_sub_mem k hw (y' := b') (by simp)).mpr hbb'⟩
      simpa using (h.F_sub_mem_iff_of_sub_mem k (y := 0) (y' := 0) hw (by simp)).mpr (by simpa)

/-- A word in the `Eₖ` maps a member of a crystal basis into `𝔪 L` or to a member modulo `𝔪 L`. -/
theorem list_prod_E_mem_or_exists (h : IsCrystalBasis F E P L B) {u : V} (hu : u ∈ B)
    (w : List κ) :
    (w.map E).prod u ∈ maximalIdeal O • L ∨
      ∃ b ∈ B, (w.map E).prod u - b ∈ maximalIdeal O • L :=
  h.symm.list_prod_F_mem_or_exists hu w

/-- For a crystal basis `(L, B)` over a local ring with maximal ideal `𝔪`, the submodule `𝔪 L` is
stable under words in the lowering operators `Fₖ`. -/
theorem list_prod_F_mem_smul (h : IsCrystalBasis F E P L B) (w : List κ) {x : V}
    (hx : x ∈ maximalIdeal O • L) : (w.map F).prod x ∈ maximalIdeal O • L := by
  induction w with
  | nil => simpa using hx
  | cons k w ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    exact h.F_mem_smul k ih

/-- For a crystal basis `(L, B)` over a local ring with maximal ideal `𝔪`, the submodule `𝔪 L` is
stable under words in the raising operators `Eₖ`. -/
theorem list_prod_E_mem_smul (h : IsCrystalBasis F E P L B) (w : List κ) {x : V}
    (hx : x ∈ maximalIdeal O • L) : (w.map E).prod x ∈ maximalIdeal O • L :=
  h.symm.list_prod_F_mem_smul w hx

/-- Let `(L, B)` be a crystal basis over a local ring with maximal ideal `𝔪`. If the raising
operator `Eₖ` maps a linear combination of members of `B` into `𝔪 L`, then the coefficients of the
members that `Eₖ` does not map into `𝔪 L` lie in `𝔪`. -/
theorem mem_maximalIdeal_of_E_sum_mem (h : IsCrystalBasis F E P L B) (k : κ) {c : B →₀ O}
    (hc : E k (c.sum fun b a => a • (b : V)) ∈ maximalIdeal O • L) {b : B}
    (hb : E k b ∉ maximalIdeal O • L) : c b ∈ maximalIdeal O := by
  classical
  let p (d : B) : Prop := E k d ∉ maximalIdeal O • L
  -- `Fₖ Eₖ` fixes the members `d` with `p d` modulo `𝔪 L`, and maps the others into `𝔪 L`.
  have hFE (d : B) : c d • F k (E k d) - c.filter p d • (d : V) ∈ maximalIdeal O • L := by
    by_cases hd : p d
    · obtain ⟨d', hd', hdd'⟩ := (h.E_mem_or_exists k d d.property).resolve_left hd
      rw [Finsupp.filter_apply_pos p c hd, ← smul_sub]
      exact Submodule.smul_mem _ _ <| (h.F_sub_mem_iff_of_sub_mem k hdd' (y' := d) (by simp)).mpr <|
        (h.F_sub_mem_iff k d' hd' d d.property).mpr hdd'
    · rw [Finsupp.filter_apply_neg p c hd, zero_smul, sub_zero]
      exact Submodule.smul_mem _ _ (h.F_mem_smul k (not_not.mp hd))
  have hsum : ((c.filter p).sum fun b a => a • (b : V)) ∈ maximalIdeal O • L := by
    have h1 := h.F_mem_smul k hc
    rw [← LinearMap.restrictScalars_apply O (E k), map_finsuppSum,
      ← LinearMap.restrictScalars_apply O (F k), map_finsuppSum] at h1
    simp only [map_smul, LinearMap.restrictScalars_apply] at h1
    have h2 : ∑ d ∈ c.support, (c d • F k (E k d) - c.filter p d • (d : V)) ∈
        maximalIdeal O • L := sum_mem fun d _ => hFE d
    rw [Finset.sum_sub_distrib] at h2
    have h3 : (c.filter p).support ⊆ c.support := by
      rw [Finsupp.support_filter]
      exact Finset.filter_subset _ _
    rw [Finsupp.sum_of_support_subset (c.filter p) h3 (fun b a => a • (b : V))
      fun d _ => zero_smul O _]
    simpa [Finsupp.sum] using sub_mem h1 h2
  simpa [Finsupp.filter_apply_pos p c hb] using h.mem_maximalIdeal_of_sum_mem _ hsum b

/-- Let `(L, B)` be a crystal basis over a local ring with maximal ideal `𝔪`. If the lowering
operator `Fₖ` maps a linear combination of members of `B` into `𝔪 L`, then the coefficients of the
members that `Fₖ` does not map into `𝔪 L` lie in `𝔪`. -/
theorem mem_maximalIdeal_of_F_sum_mem (h : IsCrystalBasis F E P L B) (k : κ) {c : B →₀ O}
    (hc : F k (c.sum fun b a => a • (b : V)) ∈ maximalIdeal O • L) {b : B}
    (hb : F k b ∉ maximalIdeal O • L) : c b ∈ maximalIdeal O :=
  h.symm.mem_maximalIdeal_of_E_sum_mem k hc hb

/-- `𝔪 L` is the sum of its intersections with the `P_μ`. -/
theorem smul_le_iSup (h : IsCrystalBasis F E P L B) :
    maximalIdeal O • L ≤ ⨆ μ, maximalIdeal O • L ⊓ (P μ).restrictScalars O := by
  refine (Submodule.smul_mono le_rfl h.le_iSup).trans ?_
  rw [Submodule.smul_iSup]
  exact iSup_mono fun μ => le_inf (Submodule.smul_mono le_rfl inf_le_left)
    (Submodule.smul_le_right.trans inf_le_right)

/-- If the subspaces `P_μ` are independent, then members of `P_μ` and `P_ν` that agree modulo `𝔪 L`
and are not in `𝔪 L` have `μ = ν`. -/
theorem index_eq_of_sub_mem (h : IsCrystalBasis F E P L B) (hP : iSupIndep P) {μ ν : X} {x y : V}
    (hx : x ∈ P μ) (hy : y ∈ P ν) (hxy : x - y ∈ maximalIdeal O • L)
    (hxL : x ∉ maximalIdeal O • L) : μ = ν := by
  by_contra hne
  have hind := ((Submodule.iSupIndep_restrictScalars_iff O).mpr hP).map_of_ker_inf_iSup_le
    (maximalIdeal O • L).mkQ
    (by rw [Submodule.ker_mkQ]; exact inf_le_left.trans h.smul_le_iSup)
  have hmk : (maximalIdeal O • L).mkQ x = (maximalIdeal O • L).mkQ y := by
    simpa only [Submodule.mkQ_apply] using (Submodule.Quotient.eq _).mpr hxy
  have h0 := Submodule.disjoint_def.mp (hind.pairwiseDisjoint hne) _
    (Submodule.mem_map_of_mem ((Submodule.restrictScalars_mem O _ _).mpr hx))
    (hmk ▸ Submodule.mem_map_of_mem ((Submodule.restrictScalars_mem O _ _).mpr hy))
  exact hxL (by simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using h0)

/-- Let `(L, B)` be a crystal basis over a local ring with maximal ideal `𝔪`. A subset of `B` that
generates `L` modulo `𝔪 L` is all of `B`. -/
theorem subset_of_le_span_sup (h : IsCrystalBasis F E P L B) {A : Set V} (hA : A ⊆ B)
    (hle : L ≤ Submodule.span O A ⊔ maximalIdeal O • L) : B ⊆ A := by
  intro b hb
  by_contra hbA
  refine h.residueBasis.linearIndependent.notMem_span_image (s := {c : B | (c : V) ∈ A})
    (x := ⟨b, hb⟩) hbA (Submodule.span_mono ?_
      ((Submodule.top_le_span_mk_smul_top_iff fun a : A => h.subset (hA a.property)).mpr
        (by simpa only [Subtype.range_coe] using hle) Submodule.mem_top))
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨a, hA a.property⟩, a.property, h.residueBasis_apply _⟩

/-! ### Change of representatives -/

/-- If every class of `B` modulo `𝔪 L` has a representative in `B'`, then `B'` spans `L` modulo
`𝔪 L`. -/
theorem le_span_sup_of_congr (h : IsCrystalBasis F E P L B) {B' : Set V}
    (hB : ∀ b ∈ B, ∃ b' ∈ B', b' - b ∈ maximalIdeal O • L) :
    L ≤ Submodule.span O B' ⊔ maximalIdeal O • L := by
  refine h.le_span_sup.trans (sup_le (Submodule.span_le.mpr fun b hb => ?_) le_sup_right)
  obtain ⟨b', hb', hbb'⟩ := hB b hb
  simpa using sub_mem (Submodule.mem_sup_left (Submodule.subset_span hb'))
    (Submodule.mem_sup_right (S := Submodule.span O B') hbb')

/-- If the members of `B'` represent classes of `B` modulo `𝔪 L`, different members different
classes, then `B'` is independent modulo `𝔪 L`. -/
private theorem mem_maximalIdeal_of_congr (h : IsCrystalBasis F E P L B) {B' : Set V}
    (hB' : ∀ b' ∈ B', ∃ b ∈ B, b' - b ∈ maximalIdeal O • L)
    (hinj : ∀ b ∈ B', ∀ b' ∈ B', b - b' ∈ maximalIdeal O • L → b = b') (c : B' →₀ O)
    (hc : (c.sum fun b a => a • (b : V)) ∈ maximalIdeal O • L) (b : B') :
    c b ∈ maximalIdeal O := by
  choose! g hgB hg using hB'
  let g' (b : B') : B := ⟨g b, hgB b b.property⟩
  have hg' : Function.Injective g' := fun x y hxy => Subtype.ext <|
    hinj x x.property y y.property <| by
      have hxy' : g x = g y := congrArg Subtype.val hxy
      simpa [hxy'] using sub_mem (hg x x.property) (hg y y.property)
  have hL (b' : B') : (b' : V) ∈ L := by
    simpa using
      add_mem (Submodule.smul_le_right (hg b' b'.property)) (h.subset (hgB b' b'.property))
  have hmk : (fun b' : B' => (Submodule.Quotient.mk ⟨b', hL b'⟩ :
        L ⧸ (maximalIdeal O • ⊤ : Submodule O L))) =
      (fun b : B => Submodule.Quotient.mk ⟨b, h.subset b.property⟩) ∘ g' :=
    funext fun b' => (Submodule.Quotient.eq _).mpr <|
      Submodule.mem_smul_top_iff _ _ _ |>.mpr (hg b' b'.property)
  refine (Submodule.linearIndependent_mk_smul_top_iff hL).mp ?_ c hc b
  rw [hmk]
  simpa only [Function.comp_def, residueBasis_apply] using
    h.residueBasis.linearIndependent.comp g' hg'

/-- Let `e` be a linear equivalence and `N` a submodule of its target whose preimage is contained in
`𝔪 L`. Then `e '' B` is independent modulo `N`. -/
private theorem mem_maximalIdeal_of_image {W : Type*} [AddCommGroup W] [Module K W] [Module O W]
    [IsScalarTower O K W] (h : IsCrystalBasis F E P L B) (e : V ≃ₗ[K] W) {N : Submodule O W}
    (hN : ∀ x, e x ∈ N → x ∈ maximalIdeal O • L) (c : e '' B →₀ O)
    (hc : (c.sum fun b a => a • (b : W)) ∈ N) (b : e '' B) : c b ∈ maximalIdeal O := by
  let g : e '' B ≃ B := (Equiv.Set.image e B e.injective).symm
  have hg (x : e '' B) : e (g x) = x :=
    congrArg Subtype.val ((Equiv.Set.image e B e.injective).apply_symm_apply x)
  have hsum : e (Finsupp.linearCombination O (fun b : B => (b : V)) (c.mapDomain g)) =
      Finsupp.linearCombination O (fun b : e '' B => (b : W)) c := by
    rw [Finsupp.linearCombination_mapDomain]
    simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply, Function.comp_def,
      hg] using Finsupp.apply_linearCombination O (e.restrictScalars O).toLinearMap
        ((fun b : B => (b : V)) ∘ g) c
  have key := h.mem_maximalIdeal_of_sum_mem (c.mapDomain g) (hN _ <| by
    rwa [← Finsupp.linearCombination_apply, hsum, Finsupp.linearCombination_apply]) (g b)
  rwa [Finsupp.mapDomain_apply_of_injective g.injective] at key

/-- If `B` and `B'` have the same classes modulo `𝔪 L`, then modulo `𝔪 L` every `Fₖ` maps `B'` to
`B' ∪ {0}`. -/
private theorem F_mem_or_exists_of_congr (h : IsCrystalBasis F E P L B) {B' : Set V}
    (hB' : ∀ b' ∈ B', ∃ b ∈ B, b' - b ∈ maximalIdeal O • L)
    (hB : ∀ b ∈ B, ∃ b' ∈ B', b' - b ∈ maximalIdeal O • L) (k : κ) (b' : V) (hb' : b' ∈ B') :
    F k b' ∈ maximalIdeal O • L ∨ ∃ c' ∈ B', F k b' - c' ∈ maximalIdeal O • L := by
  obtain ⟨b, hb, hbb'⟩ := hB' b' hb'
  refine (h.F_mem_or_exists k b hb).imp (fun hz => ?_) ?_
  · simpa using
      (h.F_sub_mem_iff_of_sub_mem k (y := 0) (y' := 0) hbb' (by simp)).mpr (by simpa using hz)
  · rintro ⟨c, hc, hbc⟩
    obtain ⟨c', hc', hcc'⟩ := hB c hc
    exact ⟨c', hc', (h.F_sub_mem_iff_of_sub_mem k hbb' hcc').mpr hbc⟩

/-- **Change of representatives.** Let `(L, B)` be a crystal basis. Let `B'` be a set of members of
the `P_μ` with the same classes modulo `𝔪 L` as `B`, in which different members have different
classes. Then `(L, B')` is a crystal basis. -/
theorem of_congr (h : IsCrystalBasis F E P L B) {B' : Set V}
    (hP : ∀ b' ∈ B', ∃ μ, b' ∈ P μ)
    (hB' : ∀ b' ∈ B', ∃ b ∈ B, b' - b ∈ maximalIdeal O • L)
    (hB : ∀ b ∈ B, ∃ b' ∈ B', b' - b ∈ maximalIdeal O • L)
    (hinj : ∀ b ∈ B', ∀ b' ∈ B', b - b' ∈ maximalIdeal O • L → b = b') :
    IsCrystalBasis F E P L B' where
  isFractionRing := h.isFractionRing
  free := h.free
  span_eq_top := h.span_eq_top
  le_iSup := h.le_iSup
  F_mem := h.F_mem
  E_mem := h.E_mem
  subset := fun b' hb' => by
    obtain ⟨b, hb, hbb'⟩ := hB' b' hb'
    simpa using add_mem (Submodule.smul_le_right hbb') (h.subset hb)
  exists_mem := hP
  le_span_sup := h.le_span_sup_of_congr hB
  mem_maximalIdeal_of_sum_mem := h.mem_maximalIdeal_of_congr hB' hinj
  F_mem_or_exists := h.F_mem_or_exists_of_congr hB' hB
  E_mem_or_exists := h.symm.F_mem_or_exists_of_congr hB' hB
  F_sub_mem_iff k b hb b' hb' := by
    obtain ⟨c, hc, hbc⟩ := hB' b hb
    obtain ⟨c', hc', hbc'⟩ := hB' b' hb'
    rw [h.F_sub_mem_iff_of_sub_mem k hbc hbc', h.E_sub_mem_iff_of_sub_mem k hbc' hbc]
    exact h.F_sub_mem_iff k c hc c' hc'

/-! ### Transport -/

section Map

variable {W : Type*} [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W]

/-- **Transport of crystal bases.** A linear equivalence that intertwines the operators and maps
each `P_μ` into `P'_μ` maps a crystal basis to a crystal basis. -/
theorem map (h : IsCrystalBasis F E P L B) (e : V ≃ₗ[K] W) {F' E' : κ → End K W}
    {P' : X → Submodule K W} (hF : ∀ k x, e (F k x) = F' k (e x))
    (hE : ∀ k x, e (E k x) = E' k (e x)) (hP : ∀ μ, ∀ x ∈ P μ, e x ∈ P' μ) :
    IsCrystalBasis F' E' P' (L.map (e.restrictScalars O).toLinearMap) (e '' B) := by
  let e' : V ≃ₗ[O] W := e.restrictScalars O
  have he : ⇑e'.toLinearMap = ⇑e := by ext x; simp [e']
  have hmem (x : V) : e x ∈ maximalIdeal O • L.map e'.toLinearMap ↔ x ∈ maximalIdeal O • L := by
    rw [← Submodule.map_smul'', Submodule.mem_map_equiv]
    simp [e']
  have hsub {g : V →ₗ[K] V} {g' : W →ₗ[K] W} (hg : ∀ x, e (g x) = g' (e x)) (x y : V) :
      g' (e x) - e y ∈ maximalIdeal O • L.map e'.toLinearMap ↔ g x - y ∈ maximalIdeal O • L := by
    rw [← hmem, map_sub, hg]
  have hmaps {g : V →ₗ[K] V} {g' : W →ₗ[K] W} (hg : ∀ x, e (g x) = g' (e x))
      (hgB : ∀ b ∈ B, g b ∈ maximalIdeal O • L ∨ ∃ c ∈ B, g b - c ∈ maximalIdeal O • L) :
      ∀ b ∈ e '' B, g' b ∈ maximalIdeal O • L.map e'.toLinearMap ∨
        ∃ c ∈ e '' B, g' b - c ∈ maximalIdeal O • L.map e'.toLinearMap := by
    rintro _ ⟨b, hb, rfl⟩
    refine (hgB b hb).imp (fun hz => by rwa [← hg, hmem]) ?_
    rintro ⟨c, hc, hbc⟩
    exact ⟨e c, Set.mem_image_of_mem e hc, (hsub hg b c).mpr hbc⟩
  have hstable {g : V →ₗ[K] V} {g' : W →ₗ[K] W} (hg : ∀ x, e (g x) = g' (e x))
      (hL : ∀ x ∈ L, g x ∈ L) : ∀ y ∈ L.map e'.toLinearMap, g' y ∈ L.map e'.toLinearMap := by
    simp only [← SetLike.mem_coe, Submodule.map_coe, he]
    exact Function.Semiconj.mapsTo_image hg (s := (L : Set V)) (t := (L : Set V))
      fun {_} hx => hL _ hx
  exact {
    isFractionRing := h.isFractionRing
    free := h.free.of_equiv (e'.submoduleMap L)
    span_eq_top := by
      have hspan : Submodule.span K (e '' L) =
          (Submodule.span K (L : Set V)).map e.toLinearMap := by
        rw [← Submodule.span_image, LinearEquiv.coe_toLinearMap]
      rw [Submodule.map_coe, he, hspan, h.span_eq_top, Submodule.map_top, LinearEquiv.range]
    le_iSup := by
      refine (Submodule.map_mono h.le_iSup).trans <| (Submodule.map_iSup _ _).trans_le <|
        iSup_mono fun μ => le_inf (Submodule.map_mono inf_le_left)
          (Submodule.map_le_iff_le_comap.mpr fun x hx => ?_)
      rw [Submodule.mem_comap, he, Submodule.restrictScalars_mem]
      exact hP μ x ((Submodule.restrictScalars_mem O _ _).mp (Submodule.mem_inf.mp hx).2)
    F_mem k := hstable (hF k) (h.F_mem k)
    E_mem k := hstable (hE k) (h.E_mem k)
    subset := by rw [Submodule.map_coe, he]; exact Set.image_mono h.subset
    exists_mem := Set.forall_mem_image.mpr fun b hb => (h.exists_mem b hb).imp fun μ => hP μ b
    le_span_sup := by
      refine (Submodule.map_mono h.le_span_sup).trans (le_of_eq ?_)
      rw [Submodule.map_sup, Submodule.map_smul'', Submodule.map_span, he]
    mem_maximalIdeal_of_sum_mem := h.mem_maximalIdeal_of_image e fun x => (hmem x).mp
    F_mem_or_exists k := hmaps (hF k) (h.F_mem_or_exists k)
    E_mem_or_exists k := hmaps (hE k) (h.E_mem_or_exists k)
    F_sub_mem_iff k := by
      rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
      rw [hsub (hF k), hsub (hE k)]
      exact h.F_sub_mem_iff k b hb b' hb' }

end Map

end IsCrystalBasis

/-! ### Crystal bases from bases over the field -/

section OfBasis

variable {ν : Type*}

variable {F E : κ → End K V} {P : X → Submodule K V}

/-- **Crystal bases from bases over the field.** Let `K` be the fraction field of `O`, let `b` be a
`K`-basis of `V` with members in the `P_μ`, and let `L` be its `O`-span. If every `Fₖ` and `Eₖ` maps
each `b n` modulo `𝔪 L` to `0` or to a member of `b`, and `Fₖ (b n) ≡ b n'` if and only if
`Eₖ (b n') ≡ b n`, then `L` and the members of `b` form a crystal basis. -/
theorem _root_.Module.Basis.isCrystalBasis [IsFractionRing O K] (b : Basis ν K V)
    (hP : ∀ n, ∃ μ, b n ∈ P μ)
    (hF : ∀ k n, F k (b n) ∈ maximalIdeal O • Submodule.span O (Set.range b) ∨
      ∃ n', F k (b n) - b n' ∈ maximalIdeal O • Submodule.span O (Set.range b))
    (hE : ∀ k n, E k (b n) ∈ maximalIdeal O • Submodule.span O (Set.range b) ∨
      ∃ n', E k (b n) - b n' ∈ maximalIdeal O • Submodule.span O (Set.range b))
    (hFE : ∀ k n n', F k (b n) - b n' ∈ maximalIdeal O • Submodule.span O (Set.range b) ↔
      E k (b n') - b n ∈ maximalIdeal O • Submodule.span O (Set.range b)) :
    IsCrystalBasis F E P (Submodule.span O (Set.range b)) (Set.range b) := by
  have hb (n : ν) : b n ∈ Submodule.span O (Set.range b) :=
    Submodule.subset_span (Set.mem_range_self n)
  have hstable {g : V →ₗ[K] V}
      (hg : ∀ n, g (b n) ∈ maximalIdeal O • Submodule.span O (Set.range b) ∨
        ∃ n', g (b n) - b n' ∈ maximalIdeal O • Submodule.span O (Set.range b)) :
      ∀ x ∈ Submodule.span O (Set.range b), g x ∈ Submodule.span O (Set.range b) := by
    have hle : (Submodule.span O (Set.range b)).map (g.restrictScalars O) ≤
        Submodule.span O (Set.range b) := by
      rw [LinearMap.map_span_le]
      rintro _ ⟨n, rfl⟩
      rw [LinearMap.restrictScalars_apply]
      rcases hg n with h | ⟨n', h⟩
      · exact Submodule.smul_le_right h
      · simpa using add_mem (Submodule.smul_le_right h) (hb n')
    exact fun x hx => by
      simpa only [LinearMap.restrictScalars_apply] using hle (Submodule.mem_map_of_mem hx)
  have hrange : Set.range b.reindexRange = Set.range b :=
    (congrArg Set.range (funext b.reindexRange_apply)).trans Subtype.range_coe
  exact {
    isFractionRing := inferInstance
    free := Module.Free.of_basis (Basis.span (b.linearIndependent.restrict_scalars' O))
    span_eq_top := by rw [Submodule.span_span_of_tower, b.span_eq]
    le_iSup := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      obtain ⟨μ, hμ⟩ := hP n
      exact Submodule.mem_iSup_of_mem μ <| Submodule.mem_inf.mpr
        ⟨hb n, (Submodule.restrictScalars_mem O _ _).mpr hμ⟩
    F_mem k := hstable (hF k)
    E_mem k := hstable (hE k)
    subset := Submodule.subset_span
    exists_mem := by rintro _ ⟨n, rfl⟩; exact hP n
    le_span_sup := le_sup_left
    mem_maximalIdeal_of_sum_mem c hc := by
      have hli := b.reindexRange.linearIndependent.restrict_scalars' O
      have h := (Basis.span hli).linearIndependent_mk_smul_top (maximalIdeal O)
      simp only [Basis.span_apply] at h
      exact (Submodule.linearIndependent_mk_smul_top_iff _).mp h c
        (by simpa only [hrange, Basis.reindexRange_apply] using hc)
    F_mem_or_exists := by simpa using hF
    E_mem_or_exists := by simpa using hE
    F_sub_mem_iff := by simpa using hFE }

/-! ### Subspaces and quotients -/

section Subquotient

variable {W ν' : Type*} [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W]
  {F' E' : κ → End K W} {P' : X → Submodule K W} {b : Basis ν K V} {b' : Basis ν' K W} {e : ν' → ν}

/-- **Quotients.** Let the `K`-basis `b` of `V` and its `O`-span be a crystal basis, and let
`g : V → W` be a linear map that sends the members `b (e j)` of `b` to the members `b' j` of a basis
of `W`, and the other members of `b` to `0`. Let `F'ₖ`, `E'ₖ` be operators on `W` with
`g (Fₖ (b (e j))) = F'ₖ (b' j)` and `g (Eₖ (b (e j))) = E'ₖ (b' j)`; these equations hold if `g`
intertwines the operators. If the `b' j` lie in the `P'_μ`, then `b'` and its `O`-span are a crystal
basis of `W`. -/
theorem IsCrystalBasis.of_map_basis_eq_or_eq_zero
    (h : IsCrystalBasis F E P (Submodule.span O (Set.range b)) (Set.range b))
    (g : V →ₗ[K] W) (hg : ∀ j, g (b (e j)) = b' j) (hg0 : ∀ n ∉ Set.range e, g (b n) = 0)
    (hF : ∀ k j, g (F k (b (e j))) = F' k (b' j))
    (hE : ∀ k j, g (E k (b (e j))) = E' k (b' j))
    (hP : ∀ j, ∃ μ, b' j ∈ P' μ) :
    IsCrystalBasis F' E' P' (Submodule.span O (Set.range b')) (Set.range b') := by
  have := h.isFractionRing
  have he : Function.Injective e := fun j l hjl => b'.injective (by rw [← hg, ← hg, hjl])
  have hFb k j := hF k j ▸ Submodule.map_mem_smul_span_range_or_exists_sub_mem hg hg0
    (by simpa using h.F_mem_or_exists k _ ⟨e j, rfl⟩)
  have hEb k j := hE k j ▸ Submodule.map_mem_smul_span_range_or_exists_sub_mem hg hg0
    (by simpa using h.E_mem_or_exists k _ ⟨e j, rfl⟩)
  -- The section `b' j ↦ b (e j)` maps `𝔪` times the span of `b'` into `𝔪` times that of `b`.
  let s : W →ₗ[K] V := b'.constr K (b ∘ e)
  have hs {y : W} (hy : y ∈ maximalIdeal O • Submodule.span O (Set.range b')) :
      s y ∈ maximalIdeal O • Submodule.span O (Set.range b) :=
    Submodule.map_mem_smul_span_range
      (fun j => by simpa [s] using Submodule.subset_span (Set.mem_range_self (e j))) hy
  -- One implication for operators `f₁`, `f₂` on `V` and `f₁'`, `f₂'` on `W`.
  have hiff {f₁ f₂ : End K V} {f₁' f₂' : End K W} {j l : ν'}
      (hf₂ : g (f₂ (b (e l))) = f₂' (b' l))
      (hb : ∀ n n', f₁ (b n) - b n' ∈ maximalIdeal O • Submodule.span O (Set.range b) →
        f₂ (b n') - b n ∈ maximalIdeal O • Submodule.span O (Set.range b))
      (hj : f₁' (b' j) ∈ maximalIdeal O • Submodule.span O (Set.range b') ∨
        ∃ m, f₁ (b (e j)) - b (e m) ∈ maximalIdeal O • Submodule.span O (Set.range b) ∧
          f₁' (b' j) - b' m ∈ maximalIdeal O • Submodule.span O (Set.range b'))
      (hjl : f₁' (b' j) - b' l ∈ maximalIdeal O • Submodule.span O (Set.range b')) :
      f₂' (b' l) - b' j ∈ maximalIdeal O • Submodule.span O (Set.range b') := by
    rcases hj with h0 | ⟨m, h1, h2⟩
    · refine absurd (hs (by simpa using sub_mem h0 hjl : b' l ∈ _)) ?_
      simpa [s] using h.notMem_smul (Set.mem_range_self (e l))
    · have hml : b' m - b' l ∈ maximalIdeal O • Submodule.span O (Set.range b') := by
        simpa using sub_mem hjl h2
      obtain rfl : m = l := he <| b.injective <| h.eq_of_sub_mem_smul ⟨e m, rfl⟩ ⟨e l, rfl⟩ <| by
        simpa [s] using hs hml
      simpa only [map_sub, hf₂, hg] using
        Submodule.map_mem_smul_span_range_of_eq_zero hg hg0 (hb _ _ h1)
  exact b'.isCrystalBasis hP (fun k j => (hFb k j).imp_right fun ⟨l, _, hl⟩ => ⟨l, hl⟩)
    (fun k j => (hEb k j).imp_right fun ⟨l, _, hl⟩ => ⟨l, hl⟩) fun k j l =>
      ⟨hiff (hE k l) (fun n n' => (h.F_sub_mem_iff k _ ⟨n, rfl⟩ _ ⟨n', rfl⟩).mp) (hFb k j),
        hiff (hF k j) (fun n n' => (h.F_sub_mem_iff k _ ⟨n', rfl⟩ _ ⟨n, rfl⟩).mpr) (hEb k l)⟩

/-- **Subspaces.** Let the `K`-basis `b` of `V` and its `O`-span be a crystal basis, and let
`g : W → V` be a linear map that sends the members `b' j` of a basis of `W` to different members
`b (e j)` of `b`. Let `F'ₖ`, `E'ₖ` be operators on `W` with `g (F'ₖ (b' j)) = Fₖ (b (e j))` and
`g (E'ₖ (b' j)) = Eₖ (b (e j))`, that is, `g` intertwines the operators. If the `b' j` lie in the
`P'_μ`, then `b'` and its `O`-span are a crystal basis of `W`. -/
theorem IsCrystalBasis.of_map_basis_eq
    (h : IsCrystalBasis F E P (Submodule.span O (Set.range b)) (Set.range b))
    (g : W →ₗ[K] V) (he : Function.Injective e) (hg : ∀ j, g (b' j) = b (e j))
    (hF : ∀ k j, g (F' k (b' j)) = F k (b (e j))) (hE : ∀ k j, g (E' k (b' j)) = E k (b (e j)))
    (hP : ∀ j, ∃ μ, b' j ∈ P' μ) :
    IsCrystalBasis F' E' P' (Submodule.span O (Set.range b')) (Set.range b') := by
  obtain ⟨r, hrg, hr, hr0⟩ := b.exists_leftInverse_of_apply_eq b' he hg
  exact h.of_map_basis_eq_or_eq_zero r hr hr0
    (fun k j => by rw [← hF, ← LinearMap.comp_apply, hrg, LinearMap.id_apply])
    (fun k j => by rw [← hE, ← LinearMap.comp_apply, hrg, LinearMap.id_apply]) hP

end Subquotient

end OfBasis

end TauCeti
