/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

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

Canonical bases are often constructed only up to signs. So the definition has a subgroup `S` of
`{1, -1}` as a parameter, and asks that the operators map `B` to `S B ∪ {0}`. For `S = ⊥` this is
the definition above, and for `S = ⊤` it is the version up to signs.

## Main definitions

* `TauCeti.IsCrystalBasis`: crystal bases, up to signs in `S`.
* `TauCeti.IsCrystalBasis.residueBasis`: the basis of `L / 𝔪 L` given by the classes of `B`.

## Main results

* `TauCeti.IsCrystalBasis.comp_index`: restriction to fewer operators.
* `TauCeti.IsCrystalBasis.symm`: the definition is symmetric in the `Fₖ` and `Eₖ`.
* `TauCeti.IsCrystalBasis.mono_sign`: a crystal basis is a crystal basis up to signs.
* `TauCeti.IsCrystalBasis.index_eq_of_sub_mem`: if the `P_μ` are independent, then members of `P_μ`
  and `P_ν` that agree modulo `𝔪 L` and are nonzero modulo `𝔪 L` have `μ = ν`.
* `TauCeti.IsCrystalBasis.of_congr`: the set `B` can be replaced by other representatives in the
  `P_μ` of the same classes modulo `𝔪 L`.
* `TauCeti.IsCrystalBasis.map`: transport along a linear equivalence that intertwines the operators.
* `TauCeti.IsCrystalBasis.of_basis`: a criterion for a `K`-basis and its `O`-span.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), §3.1.
* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  27.1.2.
-/

public section

open Module IsLocalRing

namespace TauCeti

variable {κ X K O V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [CommRing O] [IsLocalRing O] [Algebra O K] [Module O V] [IsScalarTower O K V]

/-- **Crystal bases, up to signs.** Let `Fₖ`, `Eₖ` be operators on a `K`-vector space `V` and `P_μ`
subspaces of `V`, let `O` be a local ring with maximal ideal `𝔪`, and let `S` be a subgroup of
`{1, -1}`. The pair `(L, B)` is a crystal basis of `V` up to signs in `S` if

* `K` is the fraction field of `O`;
* `L` is a free `O`-submodule of `V` that spans `V` over `K` and is the sum of its intersections
  with the `P_μ`;
* `B ⊆ L` is a set of members of the `P_μ` whose classes form a basis of `L / 𝔪 L`;
* `L` is stable under every `Fₖ` and `Eₖ`, and modulo `𝔪 L` these map each `b ∈ B` to `0` or to
  `s b'` with `b' ∈ B` and `s ∈ S`;
* for `b, b' ∈ B` and `s ∈ S`, `Fₖ b ≡ s b'` if and only if `Eₖ b' ≡ s b`.

Crystal bases without signs are the case `S = ⊥`. The case `S = ⊤` is the form up to signs.

The first two conditions say that `L` is a lattice in `V`: `V = K ⊗[O] L`.
-/
structure IsCrystalBasis (F E : κ → End K V) (P : X → Submodule K V) (S : Subgroup ℤˣ)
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
  F_congr : ∀ k, ∀ b ∈ B, F k b ∈ maximalIdeal O • L ∨
    ∃ b' ∈ B, ∃ s ∈ S, F k b - s • b' ∈ maximalIdeal O • L
  E_congr : ∀ k, ∀ b ∈ B, E k b ∈ maximalIdeal O • L ∨
    ∃ b' ∈ B, ∃ s ∈ S, E k b - s • b' ∈ maximalIdeal O • L
  F_sub_mem_iff : ∀ k, ∀ b ∈ B, ∀ b' ∈ B, ∀ s ∈ S,
    F k b - s • b' ∈ maximalIdeal O • L ↔ E k b' - s • b ∈ maximalIdeal O • L

namespace IsCrystalBasis

variable {F E : κ → End K V} {P : X → Submodule K V} {S : Subgroup ℤˣ} {L : Submodule O V}
  {B : Set V}

/-- Restriction to fewer operators: reindexing along any map. -/
theorem comp_index (h : IsCrystalBasis F E P S L B) {κ' : Type*} (g : κ' → κ) :
    IsCrystalBasis (fun k => F (g k)) (fun k => E (g k)) P S L B where
  __ := h
  F_mem k := h.F_mem (g k)
  E_mem k := h.E_mem (g k)
  F_congr k := h.F_congr (g k)
  E_congr k := h.E_congr (g k)
  F_sub_mem_iff k := h.F_sub_mem_iff (g k)

/-! ### Independence modulo `𝔪 L` -/

/-- Members of `B` are nonzero modulo `𝔪 L`. -/
theorem notMem_smul (h : IsCrystalBasis F E P S L B) {b : V} (hb : b ∈ B) :
    b ∉ maximalIdeal O • L := fun hmem => by
  have := h.mem_maximalIdeal_of_sum_mem (Finsupp.single ⟨b, hb⟩ 1) (by simpa using hmem) ⟨b, hb⟩
  simp at this

/-- A signed member of `B` is nonzero modulo `𝔪 L`. -/
theorem units_smul_notMem_smul (h : IsCrystalBasis F E P S L B) {b : V} (hb : b ∈ B)
    (s : ℤˣ) : s • b ∉ maximalIdeal O • L := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using h.notMem_smul hb
  · simpa using h.notMem_smul hb

/-- Two signed members of `B` that agree modulo `𝔪 L` come from the same member of `B`. -/
theorem eq_of_smul_sub_smul_mem (h : IsCrystalBasis F E P S L B) {b b' : V} (hb : b ∈ B)
    (hb' : b' ∈ B) {s s' : ℤˣ} (hs : s • b - s' • b' ∈ maximalIdeal O • L) : b = b' := by
  by_contra hne
  have hcast (t : ℤˣ) (x : V) : t • x = ((t : ℤ) : O) • x := by
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp
  have hu : IsUnit ((s : ℤ) : O) := s.isUnit.map (Int.castRingHom O)
  have := h.mem_maximalIdeal_of_sum_mem
    (Finsupp.single ⟨b, hb⟩ ((s : ℤ) : O) - Finsupp.single ⟨b', hb'⟩ ((s' : ℤ) : O))
    (by
      rw [Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _]
      simpa [hcast] using hs) ⟨b, hb⟩
  rw [sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by simpa using hne),
    sub_zero] at this
  exact (IsLocalRing.mem_maximalIdeal _).mp this hu

/-- Members of `B` that agree modulo `𝔪 L` are equal. -/
theorem eq_of_sub_mem_smul (h : IsCrystalBasis F E P S L B) {b b' : V} (hb : b ∈ B)
    (hb' : b' ∈ B) (hs : b - b' ∈ maximalIdeal O • L) : b = b' :=
  h.eq_of_smul_sub_smul_mem hb hb' (s := 1) (s' := 1) (by simpa using hs)

/-- If `s b ≡ t b` modulo `𝔪 L` for one `b ∈ B`, then `s x ≡ t x` for all `x ∈ L`. -/
private theorem smul_sub_smul_mem (h : IsCrystalBasis F E P S L B) {b : V} (hb : b ∈ B)
    {s t : ℤˣ} (hs : s • b - t • b ∈ maximalIdeal O • L) {x : V} (hx : x ∈ L) :
    s • x - t • x ∈ maximalIdeal O • L := by
  have hcast (y : V) : s • y - t • y = (((s : ℤ) : O) - ((t : ℤ) : O)) • y := by
    rw [sub_smul]
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp
  rw [hcast] at hs ⊢
  have hm := h.mem_maximalIdeal_of_sum_mem
    (Finsupp.single ⟨b, hb⟩ (((s : ℤ) : O) - ((t : ℤ) : O)))
    (by rwa [Finsupp.sum_single_index (by simp)]) ⟨b, hb⟩
  rw [Finsupp.single_eq_same] at hm
  exact Submodule.smul_mem_smul hm hx

/-- If `x` is zero or a signed member of `B` modulo `𝔪 L`, and `x ≡ s b` with `b ∈ B`, then the
sign `s` can be taken in `S`. -/
private theorem exists_sign (h : IsCrystalBasis F E P S L B) {x b : V} {s : ℤˣ}
    (hx : x ∈ maximalIdeal O • L ∨ ∃ b' ∈ B, ∃ s ∈ S, x - s • b' ∈ maximalIdeal O • L)
    (hb : b ∈ B) (hxb : x - s • b ∈ maximalIdeal O • L) :
    ∃ t ∈ S, x - t • b ∈ maximalIdeal O • L ∧ t • b - s • b ∈ maximalIdeal O • L := by
  rcases hx with hx | ⟨b', hb', t, ht, hxt⟩
  · exact absurd (by simpa using sub_mem hx hxb) (h.units_smul_notMem_smul hb s)
  · have hd : t • b' - s • b ∈ maximalIdeal O • L := by simpa using sub_mem hxb hxt
    obtain rfl := h.eq_of_smul_sub_smul_mem hb' hb hd
    exact ⟨t, ht, hxt, hd⟩

/-- A crystal basis up to signs in `S` is one up to signs in every larger group. In particular a
crystal basis is a crystal basis up to signs. -/
theorem mono_sign (h : IsCrystalBasis F E P S L B) {S' : Subgroup ℤˣ} (hS : S ≤ S') :
    IsCrystalBasis F E P S' L B where
  __ := h
  F_congr k b hb := (h.F_congr k b hb).imp_right
    fun ⟨b', hb', s, hs, hc⟩ => ⟨b', hb', s, hS hs, hc⟩
  E_congr k b hb := (h.E_congr k b hb).imp_right
    fun ⟨b', hb', s, hs, hc⟩ => ⟨b', hb', s, hS hs, hc⟩
  F_sub_mem_iff k b hb b' hb' s _ := by
    constructor
    · intro hc
      obtain ⟨t, ht, hct, hts⟩ := h.exists_sign (h.F_congr k b hb) hb' hc
      simpa using add_mem ((h.F_sub_mem_iff k b hb b' hb' t ht).mp hct)
        (h.smul_sub_smul_mem hb' hts (h.subset hb))
    · intro hc
      obtain ⟨t, ht, hct, hts⟩ := h.exists_sign (h.E_congr k b' hb') hb hc
      simpa using add_mem ((h.F_sub_mem_iff k b hb b' hb' t ht).mpr hct)
        (h.smul_sub_smul_mem hb hts (h.subset hb'))

/-- The definition is symmetric in the two families of operators. -/
protected theorem symm (h : IsCrystalBasis F E P S L B) : IsCrystalBasis E F P S L B where
  __ := h
  F_mem := h.E_mem
  E_mem := h.F_mem
  F_congr := h.E_congr
  E_congr := h.F_congr
  F_sub_mem_iff k b hb b' hb' s hs := (h.F_sub_mem_iff k b' hb' b hb s hs).symm

/-! ### The case without signs -/

/-- For a crystal basis without signs, `Fₖ b ≡ 0` or `Fₖ b ≡ b'` with `b' ∈ B`. -/
theorem F_congr_of_bot (h : IsCrystalBasis F E P ⊥ L B) (k : κ) {b : V} (hb : b ∈ B) :
    F k b ∈ maximalIdeal O • L ∨ ∃ b' ∈ B, F k b - b' ∈ maximalIdeal O • L := by
  simpa using h.F_congr k b hb

/-- For a crystal basis without signs, `Eₖ b ≡ 0` or `Eₖ b ≡ b'` with `b' ∈ B`. -/
theorem E_congr_of_bot (h : IsCrystalBasis F E P ⊥ L B) (k : κ) {b : V} (hb : b ∈ B) :
    E k b ∈ maximalIdeal O • L ∨ ∃ b' ∈ B, E k b - b' ∈ maximalIdeal O • L :=
  h.symm.F_congr_of_bot k hb

/-- For `b` and `b'` in a crystal basis, `Fₖ b ≡ b'` if and only if `Eₖ b' ≡ b`. -/
theorem F_sub_mem_iff_E_sub_mem (h : IsCrystalBasis F E P S L B) (k : κ) {b b' : V} (hb : b ∈ B)
    (hb' : b' ∈ B) : F k b - b' ∈ maximalIdeal O • L ↔ E k b' - b ∈ maximalIdeal O • L := by
  simpa using h.F_sub_mem_iff k b hb b' hb' 1 (one_mem S)

/-! ### The submodule `𝔪 L` -/

omit [IsLocalRing O] in
/-- A `K`-linear map that preserves `L` preserves `I L` for every ideal `I`. -/
private theorem map_mem_smul {g : V →ₗ[K] V} (hg : ∀ x ∈ L, g x ∈ L) (I : Ideal O) {x : V}
    (hx : x ∈ I • L) : g x ∈ I • L := by
  induction hx using Submodule.smul_induction_on' with
  | smul a _ y hy =>
    rw [← algebraMap_smul K a y, map_smul, algebraMap_smul]
    exact Submodule.smul_mem_smul ‹_› (hg y hy)
  | add y _ z _ hy hz => rw [map_add]; exact add_mem hy hz

/-- `𝔪 L` is stable under `Fₖ`. -/
theorem F_mem_smul (h : IsCrystalBasis F E P S L B) (k : κ) {x : V}
    (hx : x ∈ maximalIdeal O • L) : F k x ∈ maximalIdeal O • L :=
  map_mem_smul (h.F_mem k) _ hx

/-- `𝔪 L` is stable under `Eₖ`. -/
theorem E_mem_smul (h : IsCrystalBasis F E P S L B) (k : κ) {x : V}
    (hx : x ∈ maximalIdeal O • L) : E k x ∈ maximalIdeal O • L :=
  h.symm.F_mem_smul k hx

/-- `𝔪 L` is the sum of its intersections with the `P_μ`. -/
theorem smul_le_iSup (h : IsCrystalBasis F E P S L B) :
    maximalIdeal O • L ≤ ⨆ μ, maximalIdeal O • L ⊓ (P μ).restrictScalars O := by
  refine (Submodule.smul_mono le_rfl h.le_iSup).trans ?_
  rw [Submodule.smul_iSup]
  exact iSup_mono fun μ => le_inf (Submodule.smul_mono le_rfl inf_le_left)
    (Submodule.smul_le_right.trans inf_le_right)

/-- If the subspaces `P_μ` are independent, then members of `P_μ` and `P_ν` that agree modulo `𝔪 L`
and are not in `𝔪 L` have `μ = ν`. -/
theorem index_eq_of_sub_mem (h : IsCrystalBasis F E P S L B) (hP : iSupIndep P) {μ ν : X} {x y : V}
    (hx : x ∈ P μ) (hy : y ∈ P ν) (hxy : x - y ∈ maximalIdeal O • L)
    (hxL : x ∉ maximalIdeal O • L) : μ = ν := by
  by_contra hne
  have hle : ⨆ κ, maximalIdeal O • L ⊓ (P κ).restrictScalars O ≤
      (maximalIdeal O • L ⊓ (P μ).restrictScalars O) ⊔
        (⨆ κ, ⨆ _ : κ ≠ μ, P κ).restrictScalars O := by
    refine iSup_le fun κ => ?_
    rcases eq_or_ne κ μ with rfl | hκ
    · exact le_sup_left
    · exact inf_le_right.trans (le_sup_of_le_right
        (le_iSup₂_of_le (f := fun κ (_ : κ ≠ μ) => P κ) κ hκ le_rfl))
  obtain ⟨n, hn, r, hr, hnr⟩ := Submodule.mem_sup.mp (hle (h.smul_le_iSup hxy))
  have hr' : y + r ∈ ⨆ κ, ⨆ _ : κ ≠ μ, P κ :=
    add_mem ((le_iSup₂_of_le (f := fun κ (_ : κ ≠ μ) => P κ) ν (Ne.symm hne) le_rfl) hy) hr
  have hx' : x - n = y + r := by rw [sub_eq_iff_eq_add, add_assoc, add_comm r, hnr]; abel
  have h0 := Submodule.disjoint_def.mp (hP μ) _ (hx' ▸ sub_mem hx hn.2) hr'
  rw [← hx', sub_eq_zero] at h0
  exact hxL (h0 ▸ hn.1)

/-! ### Change of representatives -/

/-- If every class of `B` modulo `𝔪 L` has a representative in `B'`, then `B'` spans `L` modulo
`𝔪 L`. -/
private theorem le_span_sup_of_congr (h : IsCrystalBasis F E P S L B) {B' : Set V}
    (hB : ∀ b ∈ B, ∃ b' ∈ B', b' - b ∈ maximalIdeal O • L) :
    L ≤ Submodule.span O B' ⊔ maximalIdeal O • L := by
  refine h.le_span_sup.trans (sup_le (Submodule.span_le.mpr fun b hb => ?_) le_sup_right)
  obtain ⟨b', hb', hbb'⟩ := hB b hb
  simpa using sub_mem (Submodule.mem_sup_left (Submodule.subset_span hb'))
    (Submodule.mem_sup_right (S := Submodule.span O B') hbb')

/-- If the members of `B'` represent classes of `B` modulo `𝔪 L`, different members different
classes, then `B'` is independent modulo `𝔪 L`. -/
private theorem mem_maximalIdeal_of_congr (h : IsCrystalBasis F E P S L B) {B' : Set V}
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
  have key := h.mem_maximalIdeal_of_sum_mem (c.mapDomain g') (by
    rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
    have hd : (c.sum fun b a => a • ((b : V) - g b)) ∈ maximalIdeal O • L :=
      sum_mem fun b _ => Submodule.smul_mem _ _ (hg b b.property)
    simpa [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, g'] using sub_mem hc hd) (g' b)
  rwa [Finsupp.mapDomain_apply_of_injective hg'] at key

/-- Independence modulo `𝔪 L` is transported by an equivalence `e` that maps `𝔪 L` onto `N`. -/
private theorem mem_maximalIdeal_of_image {W : Type*} [AddCommGroup W] [Module K W] [Module O W]
    [IsScalarTower O K W] (h : IsCrystalBasis F E P S L B) (e : V ≃ₗ[K] W) {N : Submodule O W}
    (hN : ∀ x, e x ∈ N ↔ x ∈ maximalIdeal O • L) (c : e '' B →₀ O)
    (hc : (c.sum fun b a => a • (b : W)) ∈ N) (b : e '' B) : c b ∈ maximalIdeal O := by
  let g : e '' B ≃ B := (Equiv.Set.image e B e.injective).symm
  have hg (x : e '' B) : e (g x) = x :=
    congrArg Subtype.val ((Equiv.Set.image e B e.injective).apply_symm_apply x)
  have key := h.mem_maximalIdeal_of_sum_mem (c.mapDomain g) (by
    rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _, ← hN, Finsupp.sum,
      map_sum]
    refine (Finset.sum_congr rfl fun x _ => ?_ : _ = c.sum fun b a => a • (b : W)) ▸ hc
    rw [← algebraMap_smul K, map_smul, algebraMap_smul, hg]) (g b)
  rwa [Finsupp.mapDomain_apply_of_injective g.injective] at key

/-- **Change of representatives.** Let `(L, B)` be a crystal basis up to signs in `S`. Let `B'` be
a set of members of the `P_μ` with the same classes modulo `𝔪 L` as `B`, in which different members
have different classes. Then `(L, B')` is a crystal basis up to signs in `S`. -/
theorem of_congr (h : IsCrystalBasis F E P S L B) {B' : Set V}
    (hP : ∀ b' ∈ B', ∃ μ, b' ∈ P μ)
    (hB' : ∀ b' ∈ B', ∃ b ∈ B, b' - b ∈ maximalIdeal O • L)
    (hB : ∀ b ∈ B, ∃ b' ∈ B', b' - b ∈ maximalIdeal O • L)
    (hinj : ∀ b ∈ B', ∀ b' ∈ B', b - b' ∈ maximalIdeal O • L → b = b') :
    IsCrystalBasis F E P S L B' := by
  have hsmul (s : ℤˣ) {x : V} (hx : x ∈ maximalIdeal O • L) : s • x ∈ maximalIdeal O • L := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simpa using hx
  have hcongr {g : V →ₗ[K] V} (hg : ∀ x ∈ maximalIdeal O • L, g x ∈ maximalIdeal O • L)
      (hgB : ∀ b ∈ B, g b ∈ maximalIdeal O • L ∨
        ∃ c ∈ B, ∃ s ∈ S, g b - s • c ∈ maximalIdeal O • L) :
      ∀ b' ∈ B', g b' ∈ maximalIdeal O • L ∨
        ∃ c' ∈ B', ∃ s ∈ S, g b' - s • c' ∈ maximalIdeal O • L := by
    intro b' hb'
    obtain ⟨b, hb, hbb'⟩ := hB' b' hb'
    have hd := map_sub g b' b ▸ hg _ hbb'
    refine (hgB b hb).imp (fun hz => by simpa using add_mem hd hz) ?_
    rintro ⟨c, hc, s, hs, hbc⟩
    obtain ⟨c', hc', hcc'⟩ := hB c hc
    refine ⟨c', hc', s, hs, ?_⟩
    convert sub_mem (add_mem hd hbc) (hsmul s hcc') using 1
    rw [smul_sub]
    abel
  have hiff {g : V →ₗ[K] V} (hg : ∀ x ∈ maximalIdeal O • L, g x ∈ maximalIdeal O • L) (s : ℤˣ)
      {x y x' y' : V} (hx : x' - x ∈ maximalIdeal O • L) (hy : y' - y ∈ maximalIdeal O • L) :
      g x' - s • y' ∈ maximalIdeal O • L ↔ g x - s • y ∈ maximalIdeal O • L := by
    have hd := sub_mem (map_sub g x' x ▸ hg _ hx) (hsmul s hy)
    rw [← Submodule.sub_mem_iff_left _ hd]
    congr! 1
    rw [smul_sub]
    abel
  exact {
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
    F_congr k := hcongr (fun _ => h.F_mem_smul k) (h.F_congr k)
    E_congr k := hcongr (fun _ => h.E_mem_smul k) (h.E_congr k)
    F_sub_mem_iff k b hb b' hb' s hs := by
      obtain ⟨c, hc, hbc⟩ := hB' b hb
      obtain ⟨c', hc', hbc'⟩ := hB' b' hb'
      rw [hiff (fun _ => h.F_mem_smul k) s hbc hbc', hiff (fun _ => h.E_mem_smul k) s hbc' hbc]
      exact h.F_sub_mem_iff k c hc c' hc' s hs }

/-! ### Transport -/

omit [IsLocalRing O] in
/-- A `K`-linear equivalence `e` maps `I L` onto `I e(L)`. -/
private theorem mem_smul_map_iff {W : Type*} [AddCommGroup W] [Module K W] [Module O W]
    [IsScalarTower O K W] (e : V ≃ₗ[K] W) (I : Ideal O) (L : Submodule O V) {x : V} :
    e x ∈ I • L.map (e.restrictScalars O).toLinearMap ↔ x ∈ I • L := by
  rw [← Submodule.map_smul'', Submodule.mem_map_equiv]
  simp

/-- **Transport of crystal bases.** A linear equivalence that intertwines the operators and maps
each `P_μ` into `P'_μ` maps a crystal basis up to signs in `S` to another one. -/
theorem map {W : Type*} [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W]
    (h : IsCrystalBasis F E P S L B) (e : V ≃ₗ[K] W) {F' E' : κ → End K W}
    {P' : X → Submodule K W} (hF : ∀ k x, e (F k x) = F' k (e x))
    (hE : ∀ k x, e (E k x) = E' k (e x)) (hP : ∀ μ, ∀ x ∈ P μ, e x ∈ P' μ) :
    IsCrystalBasis F' E' P' S (L.map (e.restrictScalars O).toLinearMap) (e '' B) := by
  let e' : V ≃ₗ[O] W := e.restrictScalars O
  have hmem (x : V) := mem_smul_map_iff e (maximalIdeal O) L (x := x)
  have hsmul (s : ℤˣ) (x : V) : e (s • x) = s • e x := by simp [Units.smul_def]
  have hsub {g : V →ₗ[K] V} {g' : W →ₗ[K] W} (hg : ∀ x, e (g x) = g' (e x)) (s : ℤˣ) (x y : V) :
      g' (e x) - s • e y ∈ maximalIdeal O • L.map e'.toLinearMap ↔
        g x - s • y ∈ maximalIdeal O • L := by
    rw [← hmem, map_sub, hg, hsmul]
  have hcongr {g : V →ₗ[K] V} {g' : W →ₗ[K] W} (hg : ∀ x, e (g x) = g' (e x))
      (hgB : ∀ b ∈ B, g b ∈ maximalIdeal O • L ∨
        ∃ c ∈ B, ∃ s ∈ S, g b - s • c ∈ maximalIdeal O • L) :
      ∀ b ∈ e '' B, g' b ∈ maximalIdeal O • L.map e'.toLinearMap ∨
        ∃ c ∈ e '' B, ∃ s ∈ S, g' b - s • c ∈ maximalIdeal O • L.map e'.toLinearMap := by
    rintro _ ⟨b, hb, rfl⟩
    refine (hgB b hb).imp (fun hz => by rwa [← hg, hmem]) ?_
    rintro ⟨c, hc, s, hs, hbc⟩
    exact ⟨e c, Set.mem_image_of_mem e hc, s, hs, (hsub hg s b c).mpr hbc⟩
  exact {
    isFractionRing := h.isFractionRing
    free := h.free.of_equiv (e'.submoduleMap L)
    span_eq_top := by
      rw [Submodule.map_coe]
      exact (Submodule.map_span e.toLinearMap (L : Set V)).symm.trans
        (by rw [h.span_eq_top, Submodule.map_top, LinearEquiv.range])
    le_iSup := by
      refine (Submodule.map_mono h.le_iSup).trans ?_
      rw [Submodule.map_iSup]
      refine iSup_mono fun μ => ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨Submodule.mem_map_of_mem hx.1, hP μ x hx.2⟩
    F_mem k := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨F k x, h.F_mem k x hx, hF k x⟩
    E_mem k := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨E k x, h.E_mem k x hx, hE k x⟩
    subset := Set.image_mono h.subset
    exists_mem := by
      rintro _ ⟨b, hb, rfl⟩
      exact (h.exists_mem b hb).imp fun μ hμ => hP μ b hμ
    le_span_sup := by
      refine (Submodule.map_mono h.le_span_sup).trans ?_
      rw [Submodule.map_sup, Submodule.map_smul'', Submodule.map_span]
      exact le_rfl
    mem_maximalIdeal_of_sum_mem := h.mem_maximalIdeal_of_image e hmem
    F_congr k := hcongr (hF k) (h.F_congr k)
    E_congr k := hcongr (hE k) (h.E_congr k)
    F_sub_mem_iff k := by
      rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩ s hs
      rw [hsub (hF k), hsub (hE k)]
      exact h.F_sub_mem_iff k b hb b' hb' s hs }

/-! ### The basis of `L / 𝔪 L` -/

/-- The classes of the members of `B` span `L / 𝔪 L`. -/
private theorem top_le_span_mk (h : IsCrystalBasis F E P S L B) :
    ⊤ ≤ Submodule.span (O ⧸ maximalIdeal O) (Set.range fun b : B =>
      (Submodule.Quotient.mk ⟨b, h.subset b.property⟩ :
        L ⧸ (maximalIdeal O • ⊤ : Submodule O L))) := by
  have hle : Submodule.span O B ≤ L := Submodule.span_le.mpr h.subset
  have key : ∀ y (hy : y ∈ Submodule.span O B),
      (Submodule.Quotient.mk ⟨y, hle hy⟩ : L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) ∈
        Submodule.span (O ⧸ maximalIdeal O) (Set.range fun b : B =>
          (Submodule.Quotient.mk ⟨b, h.subset b.property⟩ :
            L ⧸ (maximalIdeal O • ⊤ : Submodule O L))) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
    | zero => exact zero_mem _
    | add a b _ _ iha ihb => exact add_mem iha ihb
    | smul a b hb ih =>
      have hab : (Submodule.Quotient.mk ⟨a • b, hle (Submodule.smul_mem _ a hb)⟩ :
          L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) =
          algebraMap O (O ⧸ maximalIdeal O) a • Submodule.Quotient.mk ⟨b, hle hb⟩ := by
        rw [algebraMap_smul, ← Submodule.Quotient.mk_smul, SetLike.mk_smul_mk]
      rw [hab]
      exact Submodule.smul_mem _ _ ih
  intro x _
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (h.le_span_sup hx)
  have hmk : (Submodule.Quotient.mk ⟨x, hx⟩ : L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) =
      Submodule.Quotient.mk ⟨y, hle hy⟩ := by
    rw [Submodule.Quotient.eq, Submodule.mem_smul_top_iff]
    simpa [← hyz] using hz
  exact hmk ▸ key y hy

/-- The classes of the members of `B` are linearly independent in `L / 𝔪 L`. -/
private theorem linearIndependent_mk (h : IsCrystalBasis F E P S L B) :
    LinearIndependent (O ⧸ maximalIdeal O) fun b : B =>
      (Submodule.Quotient.mk ⟨b, h.subset b.property⟩ :
        L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) := by
  let v (b : B) : L := ⟨b, h.subset b.property⟩
  rw [linearIndependent_iff]
  intro c hc
  obtain ⟨c, rfl⟩ := Finsupp.mapRange_surjective (algebraMap O (O ⧸ maximalIdeal O)) (map_zero _)
    Ideal.Quotient.mk_surjective c
  rw [Finsupp.linearCombination_mapRange_algebraMap] at hc
  have hv : (maximalIdeal O • ⊤ : Submodule O L).mkQ (Finsupp.linearCombination O v c) = 0 := by
    rw [Finsupp.apply_linearCombination, ← hc]
    congr 1
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff,
    Submodule.coe_linearCombination, Finsupp.linearCombination_apply] at hv
  ext b
  rw [Finsupp.mapRange_apply, zero_apply, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem]
  exact h.mem_maximalIdeal_of_sum_mem c hv b

/-- The classes of the members of `B` form a basis of `L / 𝔪 L` over the residue field. -/
noncomputable def residueBasis (h : IsCrystalBasis F E P S L B) :
    Basis B (O ⧸ maximalIdeal O) (L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) :=
  Basis.mk h.linearIndependent_mk h.top_le_span_mk

/-- The member of `residueBasis` at `b ∈ B` is the class of `b` modulo `𝔪 L`. -/
@[simp]
theorem residueBasis_apply (h : IsCrystalBasis F E P S L B) (b : B) :
    h.residueBasis b = Submodule.Quotient.mk ⟨b, h.subset b.property⟩ :=
  Basis.mk_apply _ _ b

end IsCrystalBasis

/-! ### Crystal bases from bases over the field -/

section OfBasis

variable {ν : Type*}

/-- The members of a `K`-basis are independent modulo `𝔪` over `O`. -/
private theorem mem_maximalIdeal_of_basis (b : Basis ν K V) (c : Set.range b →₀ O)
    (hc : (c.sum fun x a => a • (x : V)) ∈ maximalIdeal O • Submodule.span O (Set.range b))
    (x : Set.range b) : c x ∈ maximalIdeal O := by
  obtain ⟨a, ha, hac⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum (maximalIdeal O)
    ((↑) : Set.range b → V) _).mp (by rwa [Subtype.range_coe])
  have hli : LinearIndependent K ((↑) : Set.range b → V) := b.linearIndependent.linearIndepOn_id
  have hac' : a.mapRange (algebraMap O K) (map_zero _) =
      c.mapRange (algebraMap O K) (map_zero _) := hli <| by
    rw [Finsupp.linearCombination_mapRange_algebraMap,
      Finsupp.linearCombination_mapRange_algebraMap, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply]
    exact hac
  have hker : a x - c x ∈ RingHom.ker (algebraMap O K) := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    simpa using DFunLike.congr_fun hac' x
  have := sub_mem (ha x) (le_maximalIdeal (RingHom.ker_ne_top _) hker)
  rwa [sub_sub_cancel] at this

/-- Members of a `K`-basis are nonzero modulo `𝔪` times its `O`-span. -/
theorem notMem_smul_span_range_basis (b : Basis ν K V) (n : ν) :
    b n ∉ maximalIdeal O • Submodule.span O (Set.range b) := fun h => by
  have := mem_maximalIdeal_of_basis b (Finsupp.single ⟨b n, n, rfl⟩ (1 : O)) (by simpa using h)
    ⟨b n, n, rfl⟩
  simp at this

/-- Members of a `K`-basis that agree modulo `𝔪` times its `O`-span are equal. -/
theorem eq_of_sub_mem_smul_span_range_basis (b : Basis ν K V) {n n' : ν}
    (h : b n - b n' ∈ maximalIdeal O • Submodule.span O (Set.range b)) : n = n' := by
  by_contra hne
  have hne' : (⟨b n, n, rfl⟩ : Set.range b) ≠ ⟨b n', n', rfl⟩ := fun h' =>
    hne (b.injective (Subtype.ext_iff.mp h'))
  have := mem_maximalIdeal_of_basis b
    (Finsupp.single ⟨b n, n, rfl⟩ (1 : O) - Finsupp.single ⟨b n', n', rfl⟩ (1 : O))
    (by rw [Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _]; simpa using h) ⟨b n, n, rfl⟩
  rw [sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne', sub_zero] at this
  exact (IsLocalRing.mem_maximalIdeal _).mp this isUnit_one

variable {F E : κ → End K V} {P : X → Submodule K V} {S : Subgroup ℤˣ}

/-- **Crystal bases from bases over the field.** Let `K` be the fraction field of `O`, let `b` be a
`K`-basis of `V` with members in the `P_μ`, and let `L` be its `O`-span. If every `Fₖ` and `Eₖ` maps
each `b n` modulo `𝔪 L` to `0` or to `s b n'` with `s ∈ S`, and `Fₖ (b n) ≡ s b n'` if and only if
`Eₖ (b n') ≡ s b n`, then `L` and the members of `b` form a crystal basis up to signs in `S`. -/
theorem IsCrystalBasis.of_basis [IsFractionRing O K] (b : Basis ν K V) (hP : ∀ n, ∃ μ, b n ∈ P μ)
    (hF : ∀ k n, F k (b n) ∈ maximalIdeal O • Submodule.span O (Set.range b) ∨ ∃ n', ∃ s ∈ S,
      F k (b n) - s • b n' ∈ maximalIdeal O • Submodule.span O (Set.range b))
    (hE : ∀ k n, E k (b n) ∈ maximalIdeal O • Submodule.span O (Set.range b) ∨ ∃ n', ∃ s ∈ S,
      E k (b n) - s • b n' ∈ maximalIdeal O • Submodule.span O (Set.range b))
    (hFE : ∀ k n n', ∀ s ∈ S,
      F k (b n) - s • b n' ∈ maximalIdeal O • Submodule.span O (Set.range b) ↔
        E k (b n') - s • b n ∈ maximalIdeal O • Submodule.span O (Set.range b)) :
    IsCrystalBasis F E P S (Submodule.span O (Set.range b)) (Set.range b) := by
  have hsmul (s : ℤˣ) (n : ν) : s • b n ∈ Submodule.span O (Set.range b) := by
    have := Submodule.subset_span (R := O) (Set.mem_range_self (f := b) n)
    rcases Int.units_eq_one_or s with rfl | rfl <;> simpa using this
  have hstable {g : V →ₗ[K] V}
      (hg : ∀ n, g (b n) ∈ maximalIdeal O • Submodule.span O (Set.range b) ∨ ∃ n', ∃ s ∈ S,
        g (b n) - s • b n' ∈ maximalIdeal O • Submodule.span O (Set.range b)) :
      ∀ x ∈ Submodule.span O (Set.range b), g x ∈ Submodule.span O (Set.range b) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      rcases hg n with h | ⟨n', s, -, h⟩
      · exact Submodule.smul_le_right h
      · simpa using add_mem (Submodule.smul_le_right h) (hsmul s n')
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [← algebraMap_smul K a x, map_smul, algebraMap_smul]
      exact Submodule.smul_mem _ a hx
  exact {
    isFractionRing := inferInstance
    free := Module.Free.of_basis (Basis.span (b.linearIndependent.restrict_scalars' O))
    span_eq_top := by rw [Submodule.span_span_of_tower, b.span_eq]
    le_iSup := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      obtain ⟨μ, hμ⟩ := hP n
      exact Submodule.mem_iSup_of_mem μ ⟨Submodule.subset_span (Set.mem_range_self n), hμ⟩
    F_mem k := hstable (hF k)
    E_mem k := hstable (hE k)
    subset := Submodule.subset_span
    exists_mem := by rintro _ ⟨n, rfl⟩; exact hP n
    le_span_sup := le_sup_left
    mem_maximalIdeal_of_sum_mem := mem_maximalIdeal_of_basis b
    F_congr := by simpa using hF
    E_congr := by simpa using hE
    F_sub_mem_iff := by simpa using hFE }

end OfBasis

end TauCeti
