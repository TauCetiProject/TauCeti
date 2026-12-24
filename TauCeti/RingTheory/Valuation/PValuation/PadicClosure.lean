/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RingTheory.Henselization.ValuedField
public import TauCeti.RingTheory.Valuation.PValuation.Characterization
public import TauCeti.RingTheory.Valuation.PValuation.PadicallyClosed
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.RingTheory.Valuation.PValuation.Henselization
import TauCeti.RingTheory.Valuation.PValuation.SameRank
import TauCeti.RingTheory.Valuation.PrincipalMaximalIdeal

/-!
# Existence and uniqueness of p-adic closures

A *p-adic closure* of a p-valued field `(K, V)` of p-rank `d` is an algebraic extension `(M, W)`
of valued fields, `W.comap (algebraMap K M) = V`, that is p-adically closed of the same p-rank
`d`. Every p-valued field has one, inside any algebraically closed extension `Ω` of `K`. It is
unique up to isomorphism over `K` exactly when the value group of `V` is a `ℤ`-group.

The existence proof is by Zorn's lemma. Consider the pairs `(M, W)` of an intermediate field `M`
of `Ω / K`, algebraic over `K`, and a p-valuation `W` of p-rank `d` on `M` prolonging `V`, ordered
by prolongation. A nonempty chain has an upper bound: the union of its fields, with the union of
its valuation rings, which is a p-valuation of p-rank `d` because every element of it is congruent
modulo `p` to an element of the valuation ring of any fixed member of the chain
(`TauCeti.IsPValuation.exists_eq_algebraMap_add_pow_mul_of_comap_eq` and its converse
`TauCeti.IsPValuation.of_comap_eq_of_forall_exists_eq_algebraMap_add_mul`). A maximal pair is
p-adically closed: an algebraic extension `L` of `M` embeds into `Ω` over `M` since `Ω` is
algebraically closed, and a p-valuation of p-rank `d` on `L` prolonging `W` transports to the
image of `L`, which by maximality is `M` itself.

If the value group of `V` is a `ℤ`-group, an algebraic extension of the same p-rank adds no values
(`TauCeti.IsPValuation.exists_valuation_eq_algebraMap_of_isPresburgerGroup`). The henselization
`(Kʰ, Vʰ)` is algebraic over `K` of the same p-rank and henselian, so Lemma 3.7
(`TauCeti.IsPValuation.algebraMap_surjective_of_forall_exists_valuation_eq`) makes it p-adically
closed. A henselian algebraic extension `(M, W)` of `(K, V)` of the same p-rank receives the
extension of valued fields `Kʰ → M` of the universal property of the henselization, and Lemma 3.7
applied over `Kʰ` makes it an isomorphism. So every p-adic closure is `Kʰ`, by a unique
isomorphism.

If the value group of `V` is not a `ℤ`-group, some `y ∈ K` has image in the coarse value group,
that of `V[1/p]`, which is not an `ℓ`-th power, for a prime `ℓ`. Then neither is the image of
`π y`, for `π` an element with the largest value below `1`, as `π` is a unit of `V[1/p]`.
Adjoining an `ℓ`-th root of either keeps the p-rank
(`TauCeti.IsPValuation.of_comap_eq_of_pow_eq`), so there are p-adic closures `M₁` containing an
`ℓ`-th root of `y` and `M₂` containing one of `π y`. A `K`-algebra map `M₁ → M₂` would put an
`ℓ`-th root of `π` into `M₂`, whose value would lie strictly between `|π|` and `1`. But `|π|`
stays the largest value below `1` in an extension of the same p-rank
(`TauCeti.IsPValuation.valuation_le_valuation_algebraMap_of_comap_eq`).

## Main results

* `TauCeti.IsPValuation.exists_isPadicallyClosed`: a p-valuation `V` of p-rank `d` on `K` has, in
  every algebraically closed extension `Ω` of `K`, an intermediate field `M` algebraic over `K`
  with a p-valuation prolonging `V` that is p-adically closed of p-rank `d`.
* `TauCeti.IsPValuation.isPadicallyClosed_henselization`: if the value group of `V` is a
  `ℤ`-group, the henselization `Vʰ` is p-adically closed of p-rank `d`.
* `TauCeti.IsPValuation.bijective_henselizationLift`,
  `TauCeti.IsPValuation.existsUnique_algEquiv_henselization`: if the value group of `V` is a
  `ℤ`-group, every henselian algebraic extension of `(K, V)` of the same p-rank, in particular
  every p-adic closure, is `(Kʰ, Vʰ)`, by a unique isomorphism of valued fields over `K`.
* `TauCeti.IsPValuation.exists_algEquiv_comap_eq_of_isPresburgerGroup`: then any two of them are
  isomorphic as valued fields over `K`.
* `TauCeti.IsPValuation.exists_isPadicallyClosed_isEmpty_algHom`: if the value group of `V` is not
  a `ℤ`-group, there are two p-adic closures of `(K, V)` with no `K`-algebra map between them.
* `TauCeti.IsPValuation.isPresburgerGroup_iff_forall_exists_algEquiv_comap_eq`: **uniqueness of
  p-adic closures** (Theorem 3.2). The value group of `V` is a `ℤ`-group if and only if any two
  p-adic closures of `(K, V)` are isomorphic as valued fields over `K`.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, §3 (p.33), where the existence of p-adic closures is derived from Zorn's lemma,
  and Theorem 3.2 (p.37) with its proof.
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

-- The family `t` and its directedness `ht` are binders of each declaration rather than
-- `variable`s, since a `variable` cannot mention the private `Pair` and `Prolongs`.
variable {ι : Type*}

/-- The supremum of the fields of a family of pairs; for a nonempty directed family it is their
union. -/
private abbrev supField (t : ι → Pair K Ω) : IntermediateField K Ω :=
  ⨆ i, (t i).1

/-- The union of the valuation subrings of a directed family of pairs, a valuation subring of the
union of their fields. -/
private def supValuationSubring
    {t : ι → Pair K Ω} (ht : Directed Prolongs t) [Nonempty ι] :
    ValuationSubring (supField t) where
  toSubring := (⨆ i, toSubring (t i)).comap ((supField t).val : supField t →+* Ω)
  mem_or_inv_mem' z := by
    obtain ⟨i, hi⟩ :=
      (mem_iSup_of_directed (ht.mono_comp _ (g := Sigma.fst) fun _ _ h ↦ h.1)).mp z.property
    have hle := le_iSup (fun i ↦ toSubring (t i)) i
    refine ((t i).2.mem_or_inv_mem ⟨z, hi⟩).imp (fun h ↦ hle (coe_mem_toSubring.mpr h))
      fun h ↦ hle ?_
    simpa using coe_mem_toSubring.mpr h

private theorem mem_supValuationSubring
    {t : ι → Pair K Ω} (ht : Directed Prolongs t) [Nonempty ι] {z : supField t} :
    z ∈ supValuationSubring ht ↔ ∃ i, (z : Ω) ∈ toSubring (t i) :=
  Subring.mem_iSup_of_directed (ht.mono_comp _ (g := toSubring) fun _ _ h ↦ h.toSubring_le)

/-- The union of a directed family of pairs. -/
private abbrev supPair
    {t : ι → Pair K Ω} (ht : Directed Prolongs t) [Nonempty ι] : Pair K Ω :=
  ⟨supField t, supValuationSubring ht⟩

private theorem prolongs_supPair
    {t : ι → Pair K Ω} (ht : Directed Prolongs t) [Nonempty ι] (i : ι) :
    Prolongs (t i) (supPair ht) := by
  refine ⟨le_iSup (fun i ↦ (t i).1) i, ?_⟩
  ext z
  rw [ValuationSubring.mem_comap, mem_supValuationSubring, AlgHom.coe_toRingHom, coe_inclusion]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hz ↦ ⟨i, coe_mem_toSubring.mpr hz⟩⟩
  obtain ⟨k, hik, hjk⟩ := ht i j
  exact hik.mem_iff.mpr (hjk.toSubring_le hj)

/-- The union of a nonempty directed family of algebraic extensions of `(K, V)` carrying
p-valuations of p-rank `d` is again one. -/
private theorem isAlgebraicPExtension_supPair
    {t : ι → Pair K Ω} (ht : Directed Prolongs t) [Nonempty ι]
    (hv : ∀ i, IsAlgebraicPExtension p d V (t i)) : IsAlgebraicPExtension p d V (supPair ht) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨isAlgebraic_iSup fun i ↦ (hv i).1,
    ((prolongs_supPair ht i₀).comap_algebraMap).trans (hv i₀).2.1, ?_⟩
  -- Every element of the union is congruent modulo `p` to an element of the `i₀`-th member.
  let := (inclusion (le_iSup (fun i ↦ (t i).1) i₀)).toRingHom.toAlgebra
  refine (hv i₀).2.2.of_comap_eq_of_forall_exists_eq_algebraMap_add_mul
    (prolongs_supPair ht i₀).2 fun y hy ↦ ?_
  obtain ⟨j, hj⟩ := (mem_supValuationSubring ht).mp hy
  -- A common prolongation `t k` of the `i₀`-th and `j`-th members contains `y`.
  obtain ⟨k, ⟨h, hc⟩, hjk⟩ := ht i₀ j
  let := (inclusion h).toRingHom.toAlgebra
  obtain ⟨hyk, hyW⟩ := mem_toSubring.mp (hjk.toSubring_le hj)
  obtain ⟨x, hx, z, hz, hyxz⟩ :=
    (hv i₀).2.2.exists_eq_algebraMap_add_pow_mul_of_comap_eq (hv k).2.2 hc 1 hyW
  refine ⟨x, hx, inclusion (le_iSup (fun i ↦ (t i).1) k) z,
    (mem_supValuationSubring ht).mpr ⟨k, coe_mem_toSubring.mpr hz⟩, Subtype.ext ?_⟩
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
  let e : L ≃ₐ[K] φ.fieldRange := φ.equivFieldRange
  have he (l : L) : (e l : Ω) = φ l := φ.equivFieldRange_apply_coe l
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
    have : Std.Refl Prolongs (α := Pair K Ω) := ⟨prolongs_refl⟩
    have ht : Directed Prolongs fun i : c ↦ i.val.val := hc.directed
    exact ⟨⟨_, isAlgebraicPExtension_supPair ht fun i ↦ i.val.property⟩,
      fun a ha ↦ prolongs_supPair ht ⟨a, ha⟩⟩
  obtain ⟨⟨x, hx⟩, hmax⟩ := exists_maximal_of_nonempty_chains_bounded hbound
    fun hab hbc ↦ hab.trans hbc
  exact ⟨x.1, x.2, hx.1, hx.2.1,
    isPadicallyClosed_of_forall_prolongs hx fun y hy hxy ↦ (hmax ⟨y, hy⟩ hxy).1⟩

/-! ### Uniqueness of p-adic closures -/

section Uniqueness

/-- Over the henselization `(Kʰ, Vʰ)` of a p-valued field whose value group is a `ℤ`-group, an
algebraic extension `(L, W)` of the same p-rank adds no values: every value of `W` is the value of
an element of `K`, a fortiori of `Kʰ`. -/
private theorem IsPValuation.exists_valuation_eq_algebraMap_henselization
    (hV : IsPValuation p d V) (hΓ : IsPresburgerGroup V.ValueGroupˣ) {L : Type*} [Field L]
    [Algebra V.HenselizationField L] [Algebra.IsAlgebraic V.HenselizationField L]
    {W : ValuationSubring L} (hW : IsPValuation p d W)
    (hWV : W.comap (algebraMap V.HenselizationField L) = V.henselization) (y : L) :
    ∃ c : V.HenselizationField, W.valuation y = W.valuation (algebraMap _ L c) := by
  let : Algebra K L := ((algebraMap V.HenselizationField L).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K V.HenselizationField L := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.trans K V.HenselizationField L
  have hKL : W.comap (algebraMap K L) = V := by
    rw [← W.comap_comap_algebraMap (M := V.HenselizationField), hWV, V.comap_henselization]
  obtain ⟨c, hc⟩ := hV.exists_valuation_eq_algebraMap_of_isPresburgerGroup hW hKL hΓ
    (Algebra.IsAlgebraic.isAlgebraic y)
  exact ⟨algebraMap K _ c, hc⟩

/-- **The henselization is a p-adic closure** (Prestel–Roquette, Theorem 3.2). If `V` is a
p-valuation of p-rank `d` whose value group is a `ℤ`-group, then the henselization `Vʰ` is
p-adically closed of p-rank `d`. -/
theorem IsPValuation.isPadicallyClosed_henselization (hV : IsPValuation p d V)
    (hΓ : IsPresburgerGroup V.ValueGroupˣ) : IsPadicallyClosed p d V.henselization :=
  ⟨hV.henselization, fun _ _ _ _ _ hWV hW ↦
    hV.henselization.algebraMap_surjective_of_forall_exists_valuation_eq hW hWV
      (hV.exists_valuation_eq_algebraMap_henselization hΓ hW hWV)⟩

variable {M : Type*} [Field M] [Algebra K M] [Algebra.IsAlgebraic K M] {W : ValuationSubring M}

/-- Let `V` be a p-valuation of p-rank `d` whose value group is a `ℤ`-group. Then for a henselian
algebraic extension `(M, W)` of `(K, V)` of the same p-rank, the extension `Kʰ → M` of valued
fields given by the universal property of the henselization is an isomorphism. -/
theorem IsPValuation.bijective_henselizationLift (hV : IsPValuation p d V)
    (hΓ : IsPresburgerGroup V.ValueGroupˣ) [HenselianLocalRing W] (hW : IsPValuation p d W)
    (hWV : W.comap (algebraMap K M) = V) :
    Function.Bijective (ValuationSubring.henselizationLift (algebraMap K M) hWV) := by
  let : Algebra V.HenselizationField M :=
    (ValuationSubring.henselizationLift (algebraMap K M) hWV).toAlgebra
  have : IsScalarTower K V.HenselizationField M :=
    IsScalarTower.of_algebraMap_eq' (ValuationSubring.henselizationLift_comp_algebraMap _ _).symm
  have : Algebra.IsAlgebraic V.HenselizationField M := Algebra.IsAlgebraic.tower_top (K := K) _
  have hcomap := ValuationSubring.comap_henselizationLift (algebraMap K M) hWV
  exact ⟨RingHom.injective _,
    hV.henselization.algebraMap_surjective_of_forall_exists_valuation_eq hW hcomap
      (hV.exists_valuation_eq_algebraMap_henselization hΓ hW hcomap)⟩

/-- **Uniqueness of the p-adic closure** (Prestel–Roquette, Theorem 3.2). Let `V` be a p-valuation
of p-rank `d` whose value group is a `ℤ`-group. Then every henselian algebraic extension `(M, W)`
of `(K, V)` of the same p-rank, in particular every p-adic closure of `(K, V)`, is isomorphic to
the henselization `(Kʰ, Vʰ)` by a unique isomorphism of valued fields over `K`. -/
theorem IsPValuation.existsUnique_algEquiv_henselization (hV : IsPValuation p d V)
    (hΓ : IsPresburgerGroup V.ValueGroupˣ) [HenselianLocalRing W] (hW : IsPValuation p d W)
    (hWV : W.comap (algebraMap K M) = V) :
    ∃! e : V.HenselizationField ≃ₐ[K] M,
      W.comap (e : V.HenselizationField →+* M) = V.henselization := by
  let f : V.HenselizationField →ₐ[K] M :=
    { ValuationSubring.henselizationLift (algebraMap K M) hWV with
      commutes' := ValuationSubring.henselizationLift_algebraMap _ hWV }
  refine ⟨AlgEquiv.ofBijective f (hV.bijective_henselizationLift hΓ hW hWV),
    ValuationSubring.comap_henselizationLift _ hWV, fun e he ↦ AlgEquiv.ext fun x ↦ ?_⟩
  exact DFunLike.congr_fun (ValuationSubring.eq_henselizationLift _ hWV (e : _ →+* M)
    (RingHom.ext e.commutes) he.ge) x

/-- **Any two p-adic closures are isomorphic** (Prestel–Roquette, Theorem 3.2). Let `V` be a
p-valuation of p-rank `d` whose value group is a `ℤ`-group. Then any two henselian algebraic
extensions of `(K, V)` of the same p-rank, in particular any two p-adic closures of `(K, V)`, are
isomorphic as valued fields over `K`. -/
theorem IsPValuation.exists_algEquiv_comap_eq_of_isPresburgerGroup (hV : IsPValuation p d V)
    (hΓ : IsPresburgerGroup V.ValueGroupˣ) [HenselianLocalRing W] (hW : IsPValuation p d W)
    (hWV : W.comap (algebraMap K M) = V) {M' : Type*} [Field M'] [Algebra K M']
    [Algebra.IsAlgebraic K M'] {W' : ValuationSubring M'} [HenselianLocalRing W']
    (hW' : IsPValuation p d W') (hW'V : W'.comap (algebraMap K M') = V) :
    ∃ e : M ≃ₐ[K] M', W'.comap (e : M →+* M') = W := by
  obtain ⟨e, he, -⟩ := hV.existsUnique_algEquiv_henselization hΓ hW hWV
  obtain ⟨e', he', -⟩ := hV.existsUnique_algEquiv_henselization hΓ hW' hW'V
  refine ⟨e.symm.trans e', ?_⟩
  have h : (e.symm.trans e' : M →+* M') = (e' : V.HenselizationField →+* M').comp
      (e.symm : M →+* V.HenselizationField) :=
    RingHom.ext fun _ ↦ rfl
  rw [h, ← ValuationSubring.comap_comap, he', ← he, ValuationSubring.comap_comap]
  convert W.comap_id
  exact RingHom.ext e.apply_symm_apply

end Uniqueness

/-! ### Non-isomorphic p-adic closures -/

section NonUniqueness

open Module Polynomial

/-- Let `ℓ` be a prime, `x ∈ K` an element whose image in the coarse value group of `V` is not an
`ℓ`-th power, and `β ∈ Ω` an `ℓ`-th root of `x`. Then some p-adic closure of `(K, V)` inside `Ω`
contains `β`: the field `K(β)` carries a p-valuation of the same p-rank prolonging `V`. -/
private theorem IsPValuation.exists_isPadicallyClosed_mem (hV : IsPValuation p d V)
    [IsAlgClosed Ω] {ℓ : ℕ} (hℓ : ℓ.Prime) {x : K}
    (hx : ∀ c : K, (V.away p).valuation c ^ ℓ ≠ (V.away p).valuation x) {β : Ω}
    (hβ : β ^ ℓ = algebraMap K Ω x) :
    ∃ (M : IntermediateField K Ω) (W : ValuationSubring M), Algebra.IsAlgebraic K M ∧
      W.comap (algebraMap K M) = V ∧ IsPadicallyClosed p d W ∧ β ∈ M := by
  have hint : IsIntegral K β := ⟨X ^ ℓ - C x, monic_X_pow_sub_C x hℓ.ne_zero, by simp [hβ]⟩
  have : FiniteDimensional K K⟮β⟯ := adjoin.finiteDimensional hint
  have hF : finrank K K⟮β⟯ ≤ ℓ := by
    rw [adjoin.finrank hint, ← natDegree_X_pow_sub_C (n := ℓ) (a := x)]
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K β
      (X_pow_sub_C_ne_zero hℓ.pos x) (by simp [hβ]))
  -- Prolong `V` to `K⟮β⟯ = K(β)`; the prolongation keeps the p-rank.
  obtain ⟨WF, hWF⟩ := V.exists_comap_eq (algebraMap K K⟮β⟯)
  have hβF : algebraMap K K⟮β⟯ x = ⟨β, mem_adjoin_simple_self K β⟩ ^ ℓ := Subtype.ext (by simp [hβ])
  have hWFp := hV.of_comap_eq_of_pow_eq hWF hℓ hF (β := ⟨β, mem_adjoin_simple_self K β⟩)
    (by rw [hβF, map_pow]) hx
  -- A p-adic closure of `(K⟮β⟯, WF)` inside `Ω` is one of `(K, V)`.
  obtain ⟨M, W, hMalg, hWM, hW⟩ := hWFp.exists_isPadicallyClosed Ω
  have : Algebra.IsAlgebraic K⟮β⟯ (M.restrictScalars K) := hMalg
  refine ⟨M.restrictScalars K, W, Algebra.IsAlgebraic.trans K K⟮β⟯ _, ?_, hW,
    M.algebraMap_mem ⟨β, mem_adjoin_simple_self K β⟩⟩
  -- `M.restrictScalars K` is `M` with the `K`-algebra structure of the tower `K → K(β) → M`, and
  -- `W` is a valuation subring of `M`, so `W` pulled back along `K → M.restrictScalars K` is by
  -- definition `W` pulled back along `K(β) → M` and then along `K → K(β)`.
  calc W.comap (algebraMap K (M.restrictScalars K))
      = (W.comap (algebraMap K⟮β⟯ M)).comap (algebraMap K K⟮β⟯) := rfl
    _ = V := by rw [hWM, hWF]

/-- If the value group of `V` is not a `ℤ`-group, some element of `K` has image in the coarse
value group of `V` that is not an `ℓ`-th power, for some prime `ℓ`. -/
private theorem IsPValuation.exists_prime_forall_valuation_away_pow_ne (hV : IsPValuation p d V)
    (hΓ : ¬ IsPresburgerGroup V.ValueGroupˣ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ∃ y : K, ∀ c : K, (V.away p).valuation c ^ ℓ ≠ (V.away p).valuation y := by
  by_contra! h
  refine hΓ (hV.isPresburgerGroup_iff_forall_surjective_pow.mpr fun n hn ↦ ?_)
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => exact fun γ ↦ ⟨γ, pow_one γ⟩
  | mul a b ha hb =>
    obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.mp hn
    simpa [Function.comp_def, pow_mul] using (hb hb0).comp (ha ha0)
  | prime ℓ hℓ =>
    intro γ
    obtain ⟨y, hy⟩ := (V.away p).valuation_surjective γ
    obtain ⟨c, hc⟩ := h ℓ hℓ y
    obtain ⟨u, hu⟩ := (exists_unit_eq_pow_iff (a := γ) (n := ℓ)).mpr ⟨_, (hc.trans hy).symm⟩
    exact ⟨u, hu.symm⟩

/-- A p-valuation has a nonzero element `π` whose value is the largest value below `1`, and every
such element is a unit of the coarse valuation ring `V[1/p]`. -/
private theorem IsPValuation.exists_valuation_away_eq_one (hV : IsPValuation p d V) :
    ∃ π : K, π ≠ 0 ∧ V.valuation π < 1 ∧
      (∀ a : K, V.valuation a < 1 → V.valuation a ≤ V.valuation π) ∧
      (V.away p).valuation π = 1 := by
  have hV' : IsPValuation p d V.valuation.valuationSubring := by
    rwa [ValuationSubring.valuationSubring_valuation]
  obtain ⟨π, hπp, hπ⟩ := hV'.exists_prime_span_eq_maximalIdeal
  have hπ0 : (π : K) ≠ 0 := by exact_mod_cast hπp.ne_zero
  have hπ1 : V.valuation π < 1 := V.valuation.map_lt_one_of_maximalIdeal_eq_span hπ.symm
  refine ⟨π, hπ0, hπ1, fun a ha ↦ V.valuation.map_le_of_maximalIdeal_eq_span hπ.symm ha, ?_⟩
  -- `p = a π` with `a ∈ V`, so `π⁻¹ = a / p` lies in `V[1/p]`.
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hπ ▸ hV'.natCast_mem_maximalIdeal)
  have hπV : (π : K) ∈ V := (V.valuation_le_one_iff _).mp hπ1.le
  have hπinv : (π : K)⁻¹ ∈ V.away p := V.mem_away_iff.mpr ⟨1, by
    have ha' : (a : K) * π = p := by exact_mod_cast congrArg Subtype.val ha
    have haV : (a : K) ∈ V := (V.valuation_le_one_iff _).mp a.property
    simpa [← ha', mul_inv_cancel_right₀ hπ0] using haV⟩
  refine le_antisymm (((V.away p).valuation_le_one_iff _).mpr (V.le_away _ hπV)) ?_
  have h := ((V.away p).valuation_le_one_iff _).mpr hπinv
  rw [map_inv₀] at h
  exact (inv_le_one₀ ((Valuation.pos_iff _).mpr hπ0)).mp h

/-- **Non-isomorphic p-adic closures** (Prestel–Roquette, Theorem 3.2). Let `V` be a p-valuation of
p-rank `d` whose value group is not a `ℤ`-group, and `Ω` an algebraically closed field containing
`K`. Then `(K, V)` has two p-adic closures `M₁` and `M₂` inside `Ω` with no `K`-algebra map
`M₁ → M₂`; in particular they are not isomorphic over `K`, even as fields. -/
theorem IsPValuation.exists_isPadicallyClosed_isEmpty_algHom (hV : IsPValuation p d V)
    (hΓ : ¬ IsPresburgerGroup V.ValueGroupˣ) (Ω : Type v) [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] :
    ∃ (M₁ M₂ : IntermediateField K Ω) (W₁ : ValuationSubring M₁) (W₂ : ValuationSubring M₂),
      Algebra.IsAlgebraic K M₁ ∧ W₁.comap (algebraMap K M₁) = V ∧ IsPadicallyClosed p d W₁ ∧
      Algebra.IsAlgebraic K M₂ ∧ W₂.comap (algebraMap K M₂) = V ∧ IsPadicallyClosed p d W₂ ∧
      IsEmpty (M₁ →ₐ[K] M₂) := by
  -- Some `y ∈ K` has image in the coarse value group that is not an `ℓ`-th power, for a prime
  -- `ℓ`, and so has `π y`, since `π` is a unit of `V[1/p]`.
  obtain ⟨ℓ, hℓ, y, hy⟩ := hV.exists_prime_forall_valuation_away_pow_ne hΓ
  have hy0 : y ≠ 0 := fun h ↦ hy 0 (by simp [h, hℓ.ne_zero])
  obtain ⟨π, hπ0, hπ1, hπmax, hπaway⟩ := hV.exists_valuation_away_eq_one
  have hπy (c : K) : (V.away p).valuation c ^ ℓ ≠ (V.away p).valuation (π * y) := by
    rw [map_mul, hπaway, one_mul]
    exact hy c
  -- `M₁` contains an `ℓ`-th root `β₁` of `y`, and `M₂` one `β₂` of `π y`.
  obtain ⟨β₁, hβ₁⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω y) hℓ.pos
  obtain ⟨β₂, hβ₂⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (π * y)) hℓ.pos
  obtain ⟨M₁, W₁, h₁alg, h₁V, h₁, hβ₁M⟩ := hV.exists_isPadicallyClosed_mem hℓ hy hβ₁
  obtain ⟨M₂, W₂, h₂alg, h₂V, h₂, hβ₂M⟩ := hV.exists_isPadicallyClosed_mem hℓ hπy hβ₂
  refine ⟨M₁, M₂, W₁, W₂, h₁alg, h₁V, h₁, h₂alg, h₂V, h₂, ⟨fun φ ↦ ?_⟩⟩
  -- Then `z = β₂ / φ β₁ ∈ M₂` is an `ℓ`-th root of `π`.
  have hφβ₁ : φ ⟨β₁, hβ₁M⟩ ^ ℓ = algebraMap K M₂ y := by
    rw [← map_pow, show (⟨β₁, hβ₁M⟩ : M₁) ^ ℓ = algebraMap K M₁ y from Subtype.ext (by simp [hβ₁]),
      φ.commutes]
  have hβ₂' : (⟨β₂, hβ₂M⟩ : M₂) ^ ℓ = algebraMap K M₂ (π * y) := Subtype.ext (by simp [hβ₂])
  set z := (⟨β₂, hβ₂M⟩ : M₂) / φ ⟨β₁, hβ₁M⟩
  have hz : z ^ ℓ = algebraMap K M₂ π := by
    rw [div_pow, hβ₂', hφβ₁, map_mul, mul_div_assoc, div_self (by simpa using hy0), mul_one]
  -- Its value lies strictly between `|π|` and `1`, which is impossible.
  have hle := ValuationSubring.valuation_algebraMap_le_iff h₂V
  have hπW : W₂.valuation (algebraMap K M₂ π) < 1 := by
    simpa only [not_le, map_one, Valuation.map_one] using (hle 1 π).not.mpr hπ1.not_ge
  have hzℓ : W₂.valuation z ^ ℓ = W₂.valuation (algebraMap K M₂ π) := by rw [← map_pow, hz]
  have hz0 : 0 < W₂.valuation z :=
    (Valuation.pos_iff _).mpr fun h ↦ hπ0 <| (algebraMap K M₂).injective <| by
      rw [map_zero, ← hz, h, zero_pow hℓ.ne_zero]
  have hz1 : W₂.valuation z < 1 :=
    (pow_lt_one_iff_of_nonneg zero_le hℓ.ne_zero).mp (hzℓ ▸ hπW)
  have hmax := hV.valuation_le_valuation_algebraMap_of_comap_eq h₂.isPValuation h₂V hπmax hz1
  rw [← hzℓ] at hmax
  exact (pow_lt_self_of_lt_one₀ hz0 hz1 hℓ.one_lt).not_ge hmax

/-- **Uniqueness of p-adic closures characterizes `ℤ`-groups** (Prestel–Roquette, Theorem 3.2). Let
`V` be a p-valuation of p-rank `d`, and `Ω` an algebraically closed field containing `K`. Then the
value group of `V` is a `ℤ`-group if and only if any two p-adic closures of `(K, V)` inside `Ω` are
isomorphic as valued fields over `K`. -/
theorem IsPValuation.isPresburgerGroup_iff_forall_exists_algEquiv_comap_eq
    (hV : IsPValuation p d V) (Ω : Type v) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] :
    IsPresburgerGroup V.ValueGroupˣ ↔
      ∀ (M₁ M₂ : IntermediateField K Ω) (W₁ : ValuationSubring M₁) (W₂ : ValuationSubring M₂),
        Algebra.IsAlgebraic K M₁ → W₁.comap (algebraMap K M₁) = V → IsPadicallyClosed p d W₁ →
        Algebra.IsAlgebraic K M₂ → W₂.comap (algebraMap K M₂) = V → IsPadicallyClosed p d W₂ →
        ∃ e : M₁ ≃ₐ[K] M₂, W₂.comap (e : M₁ →+* M₂) = W₁ := by
  refine ⟨fun hΓ M₁ M₂ W₁ W₂ _ h₁V h₁ _ h₂V h₂ ↦ ?_, fun h ↦ ?_⟩
  · have := h₁.henselianLocalRing
    have := h₂.henselianLocalRing
    exact hV.exists_algEquiv_comap_eq_of_isPresburgerGroup hΓ h₁.isPValuation h₁V
      h₂.isPValuation h₂V
  · by_contra hΓ
    obtain ⟨M₁, M₂, W₁, W₂, h₁alg, h₁V, h₁, h₂alg, h₂V, h₂, hempty⟩ :=
      hV.exists_isPadicallyClosed_isEmpty_algHom hΓ Ω
    obtain ⟨e, -⟩ := h M₁ M₂ W₁ W₂ h₁alg h₁V h₁ h₂alg h₂V h₂
    exact hempty.false e.toAlgHom

end NonUniqueness

end TauCeti
