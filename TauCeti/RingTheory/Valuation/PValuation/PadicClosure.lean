/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RingTheory.Valuation.PValuation.PadicallyClosed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.RingTheory.Valuation.PValuation.SameRank

/-!
# Existence of p-adic closures

A *p-adic closure* of a p-valued field `(K, V)` of p-rank `d` is an algebraic extension `(M, W)`
of valued fields, `W.comap (algebraMap K M) = V`, that is p-adically closed of the same p-rank
`d`. Every p-valued field has one, inside any algebraically closed extension `Ω` of `K`.

The proof is by Zorn's lemma. Consider the pairs `(M, W)` of an intermediate field `M` of `Ω / K`,
algebraic over `K`, and a p-valuation `W` of p-rank `d` on `M` prolonging `V`, ordered by
prolongation. A chain has an upper bound: the union of its fields, with the union of its valuation
rings, which is a p-valuation of p-rank `d` because every element of it is congruent modulo `p`
to an element of the valuation ring of any fixed member of the chain
(`TauCeti.IsPValuation.exists_eq_algebraMap_add_pow_mul_of_comap_eq` and its converse
`TauCeti.IsPValuation.of_comap_eq_of_forall_exists_eq_algebraMap_add_mul`). A maximal pair is
p-adically closed: an algebraic extension `L` of `M` embeds into `Ω` over `M` since `Ω` is
algebraically closed, and a p-valuation of p-rank `d` on `L` prolonging `W` transports to the
image of `L`, which by maximality is `M` itself.

## Main results

* `TauCeti.IsPValuation.exists_isPadicallyClosed`: a p-valuation `V` of p-rank `d` on `K` has, in
  every algebraically closed extension `Ω` of `K`, an intermediate field `M` algebraic over `K`
  with a p-valuation prolonging `V` that is p-adically closed of p-rank `d`.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, §3 (p.33), where the existence of p-adic closures is derived from Zorn's lemma.
-/

public section

open IntermediateField

namespace TauCeti

universe u v

variable {K : Type u} [Field K] {Ω : Type v} [Field Ω] [Algebra K Ω] {p d : ℕ}
  {V : ValuationSubring K}

variable (K Ω) in
/-- An intermediate field of `Ω / K` together with a valuation subring of it. -/
private abbrev Pair := Σ M : IntermediateField K Ω, ValuationSubring M

/-- `y` prolongs `x`: the field of `x` lies in that of `y`, and the valuation subring of `y`
pulls back to that of `x`. -/
private def Prolongs (x y : Pair K Ω) : Prop :=
  ∃ h : x.1 ≤ y.1, y.2.comap (inclusion h : x.1 →+* y.1) = x.2

private theorem prolongs_refl (x : Pair K Ω) : Prolongs x x :=
  ⟨le_rfl, by ext; simp⟩

private theorem Prolongs.trans {x y z : Pair K Ω} (hxy : Prolongs x y) (hyz : Prolongs y z) :
    Prolongs x z := by
  obtain ⟨hxy, hxy'⟩ := hxy
  obtain ⟨hyz, hyz'⟩ := hyz
  refine ⟨hxy.trans hyz, ?_⟩
  rw [← hxy', ← hyz', ValuationSubring.comap_comap]
  ext
  simp

/-- The valuation subring of a pair, as a subring of `Ω`. -/
private def toSubring (x : Pair K Ω) : Subring Ω :=
  x.2.toSubring.map (x.1.val : x.1 →+* Ω)

private theorem coe_mem_toSubring {x : Pair K Ω} {z : x.1} : (z : Ω) ∈ toSubring x ↔ z ∈ x.2 :=
  ⟨fun ⟨_, hw, hwz⟩ ↦ Subtype.ext hwz ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩

private theorem mem_toSubring {x : Pair K Ω} {z : Ω} :
    z ∈ toSubring x ↔ ∃ h : z ∈ x.1, ⟨z, h⟩ ∈ x.2 :=
  ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ ⟨w.property, hw⟩, fun ⟨_, hz⟩ ↦ ⟨_, hz, rfl⟩⟩

private theorem Prolongs.mem_iff {x y : Pair K Ω} (h : Prolongs x y) {z : x.1} :
    z ∈ x.2 ↔ (z : Ω) ∈ toSubring y := by
  obtain ⟨h, hc⟩ := h
  rw [← hc, ValuationSubring.mem_comap, ← coe_mem_toSubring]
  simp

private theorem Prolongs.toSubring_le {x y : Pair K Ω} (h : Prolongs x y) :
    toSubring x ≤ toSubring y := fun _ hz ↦
  have ⟨_, hz⟩ := mem_toSubring.mp hz
  h.mem_iff.mp hz

private theorem Prolongs.comap_algebraMap {x y : Pair K Ω} (h : Prolongs x y) :
    y.2.comap (algebraMap K y.1) = x.2.comap (algebraMap K x.1) := by
  obtain ⟨h, hc⟩ := h
  rw [← hc, ValuationSubring.comap_comap, AlgHom.comp_algebraMap]

variable (p d V) in
/-- A pair is an algebraic extension of `(K, V)` carrying a p-valuation of p-rank `d`. -/
private def IsAlgebraicPExtension (x : Pair K Ω) : Prop :=
  Algebra.IsAlgebraic K x.1 ∧ x.2.comap (algebraMap K x.1) = V ∧ IsPValuation p d x.2

/-! ### Upper bounds of chains -/

section Chain

-- The family `t` and the chain condition `ht` are binders of each declaration rather than
-- `variable`s, since a `variable` cannot mention the private `Pair` and `Prolongs`.
variable {ι : Type*}

private theorem directed_of_prolongs
    {t : ι → Pair K Ω} (ht : ∀ i j, Prolongs (t i) (t j) ∨ Prolongs (t j) (t i))
    {β : Type*} [Preorder β]
    (f : Pair K Ω → β)
    (hf : ∀ x y, Prolongs x y → f x ≤ f y) : Directed (· ≤ ·) fun i ↦ f (t i) := fun i j ↦
  (ht i j).elim (fun h ↦ ⟨j, hf _ _ h, le_rfl⟩) fun h ↦ ⟨i, le_rfl, hf _ _ h⟩

/-- The union of the fields of a family of pairs. -/
private abbrev supField (t : ι → Pair K Ω) : IntermediateField K Ω :=
  ⨆ i, (t i).1

private theorem exists_mem_of_mem_supField
    {t : ι → Pair K Ω} (ht : ∀ i j, Prolongs (t i) (t j) ∨ Prolongs (t j) (t i)) [Nonempty ι]
    {z : Ω} (hz : z ∈ supField t) :
    ∃ i, z ∈ (t i).1 := by
  rwa [supField, ← SetLike.mem_coe, coe_iSup_of_directed (t := fun i ↦ (t i).1)
    (directed_of_prolongs ht _ fun _ _ h ↦ h.1),
    Set.mem_iUnion] at hz

/-- The union of the valuation subrings of a chain of pairs, a valuation subring of the union of
their fields. -/
private def supValuationSubring
    {t : ι → Pair K Ω} (ht : ∀ i j, Prolongs (t i) (t j) ∨ Prolongs (t j) (t i)) [Nonempty ι] :
    ValuationSubring (supField t) where
  toSubring := (⨆ i, toSubring (t i)).comap ((supField t).val : supField t →+* Ω)
  mem_or_inv_mem' z := by
    obtain ⟨i, hi⟩ := exists_mem_of_mem_supField ht z.property
    have hle := le_iSup (fun i ↦ toSubring (t i)) i
    refine ((t i).2.mem_or_inv_mem ⟨z, hi⟩).imp (fun h ↦ hle (coe_mem_toSubring.mpr h))
      fun h ↦ hle ?_
    simpa using coe_mem_toSubring.mpr h

private theorem mem_supValuationSubring
    {t : ι → Pair K Ω} (ht : ∀ i j, Prolongs (t i) (t j) ∨ Prolongs (t j) (t i)) [Nonempty ι]
    {z : supField t} :
    z ∈ supValuationSubring ht ↔ ∃ i, (z : Ω) ∈ toSubring (t i) :=
  Subring.mem_iSup_of_directed (directed_of_prolongs ht toSubring fun _ _ h ↦ h.toSubring_le)

/-- The union of a chain of pairs. -/
private abbrev supPair
    {t : ι → Pair K Ω} (ht : ∀ i j, Prolongs (t i) (t j) ∨ Prolongs (t j) (t i)) [Nonempty ι] :
    Pair K Ω :=
  ⟨supField t, supValuationSubring ht⟩

private theorem prolongs_supPair
    {t : ι → Pair K Ω} (ht : ∀ i j, Prolongs (t i) (t j) ∨ Prolongs (t j) (t i))
    [Nonempty ι] (i : ι) :
    Prolongs (t i) (supPair ht) := by
  refine ⟨le_iSup (fun i ↦ (t i).1) i, ?_⟩
  ext z
  rw [ValuationSubring.mem_comap, mem_supValuationSubring, AlgHom.coe_toRingHom, coe_inclusion]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hz ↦ ⟨i, coe_mem_toSubring.mpr hz⟩⟩
  rcases ht i j with h | h
  · exact h.mem_iff.mpr hj
  · exact coe_mem_toSubring.mp (h.toSubring_le hj)

/-- The union of a nonempty chain of algebraic extensions of `(K, V)` carrying p-valuations of
p-rank `d` is again one. -/
private theorem isAlgebraicPExtension_supPair
    {t : ι → Pair K Ω} (ht : ∀ i j, Prolongs (t i) (t j) ∨ Prolongs (t j) (t i)) [Nonempty ι]
    (hv : ∀ i, IsAlgebraicPExtension p d V (t i)) : IsAlgebraicPExtension p d V (supPair ht) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨isAlgebraic_iSup fun i ↦ (hv i).1,
    ((prolongs_supPair ht i₀).comap_algebraMap).trans (hv i₀).2.1, ?_⟩
  -- Every element of the union is congruent modulo `p` to an element of the `i₀`-th member.
  let := (inclusion (le_iSup (fun i ↦ (t i).1) i₀)).toRingHom.toAlgebra
  refine (hv i₀).2.2.of_comap_eq_of_forall_exists_eq_algebraMap_add_mul
    (prolongs_supPair ht i₀).2 fun y hy ↦ ?_
  obtain ⟨j, hj⟩ := (mem_supValuationSubring ht).mp hy
  rcases ht j i₀ with h | ⟨h, hc⟩
  · obtain ⟨hy₀, hyW⟩ := mem_toSubring.mp (h.toSubring_le hj)
    exact ⟨⟨y, hy₀⟩, hyW, 0, zero_mem _, Subtype.ext (by simp [RingHom.algebraMap_toAlgebra])⟩
  · let := (inclusion h).toRingHom.toAlgebra
    obtain ⟨hyj, hyW⟩ := mem_toSubring.mp hj
    obtain ⟨x, hx, z, hz, hyxz⟩ :=
      (hv i₀).2.2.exists_eq_algebraMap_add_pow_mul_of_comap_eq (hv j).2.2 hc 1 hyW
    refine ⟨x, hx, inclusion (le_iSup (fun i ↦ (t i).1) j) z,
      (mem_supValuationSubring ht).mpr ⟨j, coe_mem_toSubring.mpr hz⟩, Subtype.ext ?_⟩
    simpa [RingHom.algebraMap_toAlgebra] using congrArg Subtype.val hyxz

end Chain

/-! ### Maximal pairs -/

/-- A pair that no algebraic extension of `(K, V)` with a p-valuation of p-rank `d` properly
prolongs is p-adically closed of p-rank `d`. -/
private theorem isPadicallyClosed_of_forall_prolongs [IsAlgClosed Ω] {x : Pair K Ω}
    (hx : IsAlgebraicPExtension p d V x)
    (hmax : ∀ y, IsAlgebraicPExtension p d V y → Prolongs x y → y.1 ≤ x.1) :
    IsPadicallyClosed p d x.2 := by
  obtain ⟨M, O⟩ := x
  obtain ⟨_, hOV, hO⟩ := hx
  refine ⟨hO, fun L _ _ _ W hWO hW ↦ ?_⟩
  let : Algebra K L := ((algebraMap M L).comp (algebraMap K M)).toAlgebra
  have : IsScalarTower K M L := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.trans K M L
  -- An embedding `φ` of `L` into `Ω` over `M`, and the copy `φ(L)` of `(L, W)` in `Ω`.
  let φ : L →ₐ[K] Ω := (IsAlgClosed.lift : L →ₐ[M] Ω).restrictScalars K
  have hφ (z : M) : φ (algebraMap M L z) = z := (IsAlgClosed.lift : L →ₐ[M] Ω).commutes z
  -- `AlgEquiv.ofInjectiveField φ` lands in `φ.range`, whose underlying type is that of
  -- `φ.fieldRange`, as in Mathlib's `FieldTheory.AlgebraicClosure`.
  let e : L ≃ₐ[K] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  have he (l : L) : (e l : Ω) = φ l := AlgEquiv.ofInjective_apply φ _ l
  have hle : M ≤ φ.fieldRange := fun z hz ↦ ⟨algebraMap M L ⟨z, hz⟩, hφ _⟩
  have hcomp : (e.symm : φ.fieldRange →+* L).comp (inclusion hle) = algebraMap M L := by
    ext z
    exact e.symm_apply_eq.mpr (Subtype.ext (by rw [he, hφ, AlgHom.coe_toRingHom, coe_inclusion]))
  have hy : Prolongs ⟨M, O⟩ ⟨φ.fieldRange, W.comap (e.symm : φ.fieldRange →+* L)⟩ :=
    ⟨hle, by rw [ValuationSubring.comap_comap, hcomp, hWO]⟩
  have hL := hmax _ ⟨e.isAlgebraic, hy.comap_algebraMap.trans hOV,
    hW.comap_ringEquiv e.symm.toRingEquiv⟩ hy
  -- By maximality `φ(L) ⊆ M`, so `M → L` is onto.
  exact fun l ↦ ⟨⟨φ l, hL (φ.mem_fieldRange.mpr ⟨l, rfl⟩)⟩, φ.toRingHom.injective (hφ _)⟩

/-- **Existence of p-adic closures** (Prestel–Roquette, §3). Let `V` be a p-valuation of p-rank
`d` on `K`, and `Ω` an algebraically closed field containing `K`. Then some intermediate field `M`
of `Ω / K`, algebraic over `K`, carries a valuation subring `W` prolonging `V` that is p-adically
closed of p-rank `d`. -/
theorem IsPValuation.exists_isPadicallyClosed (hV : IsPValuation p d V) (Ω : Type v) [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω] :
    ∃ (M : IntermediateField K Ω) (W : ValuationSubring M), Algebra.IsAlgebraic K M ∧
      W.comap (algebraMap K M) = V ∧ IsPadicallyClosed p d W := by
  -- The base pair: `K` itself, as the intermediate field `⊥`, with `V`.
  let e : (⊥ : IntermediateField K Ω) ≃+* K := (botEquiv K Ω).toRingEquiv
  have h₀ : IsAlgebraicPExtension p d V ⟨⊥, V.comap (e : (⊥ : IntermediateField K Ω) →+* K)⟩ :=
    ⟨(botEquiv K Ω).symm.isAlgebraic, by ext; simp [e, ValuationSubring.mem_comap],
      hV.comap_ringEquiv e⟩
  have : Nonempty {x : Pair K Ω // IsAlgebraicPExtension p d V x} := ⟨⟨_, h₀⟩⟩
  -- A nonempty chain is bounded by its union.
  have hbound (c : Set {x : Pair K Ω // IsAlgebraicPExtension p d V x})
      (hc : IsChain (fun a b : {x : Pair K Ω // IsAlgebraicPExtension p d V x} ↦
        Prolongs a.val b.val) c) (hne : c.Nonempty) :
      ∃ b : {x : Pair K Ω // IsAlgebraicPExtension p d V x}, ∀ a ∈ c, Prolongs a.val b.val := by
    have : Nonempty c := hne.to_subtype
    have ht (i j : c) : Prolongs i.val.val j.val.val ∨ Prolongs j.val.val i.val.val := by
      by_cases hij : i = j
      · exact .inl (hij ▸ prolongs_refl _)
      · exact hc i.property j.property (Subtype.coe_injective.ne hij)
    exact ⟨⟨_, isAlgebraicPExtension_supPair ht fun i ↦ i.val.property⟩,
      fun a ha ↦ prolongs_supPair ht ⟨a, ha⟩⟩
  obtain ⟨⟨x, hx⟩, hmax⟩ := exists_maximal_of_nonempty_chains_bounded hbound
    fun hab hbc ↦ hab.trans hbc
  exact ⟨x.1, x.2, hx.1, hx.2.1,
    isPadicallyClosed_of_forall_prolongs hx fun y hy hxy ↦ (hmax ⟨y, hy⟩ hxy).1⟩

end TauCeti
