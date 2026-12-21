/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Span.Basic
public import TauCeti.RingTheory.DisplayFrame.Basic

/-!
# Relative frames (`O`-frames)

Fix a commutative ring `O`, an element `π ∈ O` and a natural number `q`; in applications `O` is
the ring of integers of a finite extension of `ℚ_p`, `π` a uniformizer and `q` the cardinality of
the residue field. An *`O`-frame* is a quadruple `(S, I, σ, σ₁)` consisting of an `O`-algebra `S`,
an ideal `I` of `S` with `I + π S` contained in the Jacobson radical of `S`, an `O`-algebra
endomorphism `σ` of `S` lifting the `q`-power map modulo `π`, and a `σ`-semilinear map
`σ₁ : I → S` whose image generates the unit ideal of `S` (`TauCeti.RelativeDisplayFrame`).
Windows over `O`-frames are the coefficient objects of the theory of strict formal `O`-modules:
over an `O`-algebra `R` in which `π` is nilpotent, the relative Witt vectors `W_O(R)` with their
Frobenius and the inverse of their Verschiebung form an `O`-frame, whose windows are the
`O`-displays.

An `O`-frame lifts the `q`-power Frobenius, not the `p`-power one, and its Frobenius is
`O`-linear. For `O = ℤ_p`, `π = p` and `q = p` it is a frame in the sense of
`TauCeti.DisplayFrame` (`TauCeti.RelativeDisplayFrame.toDisplayFrame`), with the same frame
constant. Conversely every frame is a `ℤ`-frame for `π = p` and `q = p`
(`TauCeti.DisplayFrame.toRelativeDisplayFrame`), and the two constructions are inverse
(`TauCeti.DisplayFrame.equivRelativeDisplayFrame`), so the results on `O`-frames, their
`u`-homomorphisms and their windows apply to frames. In general an `O`-frame is not a frame: for
`O = W(𝔽_{p²})`, `π = p` and `q = p²`, the frame `(O, p O, id, σ₁)` with `σ₁ (p x) = x` is an
`O`-frame (`TauCeti.RelativeDisplayFrame.ofFrobeniusLift` with `σ = id`), but the identity lifts
no `p`-power Frobenius of `𝔽_{p²}`.

As for frames, the image of `σ₁` generating `S` gives a unique *frame constant* `θ ∈ S` with
`σ a = θ * σ₁ a` for `a ∈ I` (`TauCeti.RelativeDisplayFrame.constant`).

For a unit `u` of `S'`, a *`u`-homomorphism* `(S, I, σ, σ₁) → (S', I', σ', σ₁')` is an `O`-algebra
map `α : S → S'` with `α I ⊆ I'`, `α ∘ σ = σ' ∘ α` and `u * α (σ₁ a) = σ₁' (α a)` for `a ∈ I`
(`TauCeti.RelativeDisplayFrame.Hom`); it is *strict* when `u = 1`. It carries the frame constant
`θ` to `u * θ'` (`TauCeti.RelativeDisplayFrame.Hom.map_constant`), and a `v`-homomorphism `β`
after a `u`-homomorphism is a `v * β u`-homomorphism (`TauCeti.RelativeDisplayFrame.Hom.comp`);
since `β 1 = 1`, strict homomorphisms compose to strict ones
(`TauCeti.RelativeDisplayFrame.Hom.compStrict`). A homomorphism can be re-indexed along an equality
of units (`TauCeti.RelativeDisplayFrame.Hom.copyUnit`), and up to this re-indexing composition is
unital and associative; strict composition is unital and associative on the nose
(`TauCeti.RelativeDisplayFrame.Hom.compStrict_assoc`).

## Main definitions

* `TauCeti.RelativeDisplayFrame π q I`: the `O`-frame structures `(σ, σ₁)` on an `O`-algebra `S`
  with an ideal `I`.
* `TauCeti.RelativeDisplayFrame.constant`: the frame constant `θ`.
* `TauCeti.RelativeDisplayFrame.Hom F F' u`: `u`-homomorphisms of `O`-frames, with `id`, `comp`,
  `copyUnit` and the strict composite `compStrict`.
* `TauCeti.RelativeDisplayFrame.ofFrobeniusLift`: the `O`-frame `(S, π S, σ, σ₁)` with
  `σ₁ (π a) = σ a`, for `π` a non-zero-divisor of `S` in its Jacobson radical.
* `TauCeti.RelativeDisplayFrame.toDisplayFrame`: an `O`-frame with `π = p` in `S` and `q = p` as a
  frame in the sense of `TauCeti.DisplayFrame`; `TauCeti.RelativeDisplayFrame.Hom.toDisplayFrameHom`
  does the same for strict homomorphisms.
* `TauCeti.DisplayFrame.toRelativeDisplayFrame`: a frame as a `ℤ`-frame for `π = p` and `q = p`;
  `TauCeti.DisplayFrame.Hom.toRelativeDisplayFrameHom` does the same for strict homomorphisms, and
  `TauCeti.DisplayFrame.equivRelativeDisplayFrame` identifies frames with these `ℤ`-frames.

## Main results

* `TauCeti.RelativeDisplayFrame.ext`: an `O`-frame structure is determined by `σ` and `σ₁`.
* `TauCeti.RelativeDisplayFrame.eq_of_forall_divFrobenius_smul_eq`: an element of an `S`-module is
  determined by its multiples by the values of `σ₁`.
* `TauCeti.RelativeDisplayFrame.frobenius_eq_constant_mul`,
  `TauCeti.RelativeDisplayFrame.eq_constant_iff`: the frame constant is the unique `θ` with
  `σ a = θ * σ₁ a` on `I`.
* `TauCeti.RelativeDisplayFrame.Hom.map_constant`: a `u`-homomorphism carries `θ` to `u * θ'`.
* `TauCeti.RelativeDisplayFrame.constant_ofFrobeniusLift`: the frame constant of
  `ofFrobeniusLift` is `π`.
* `TauCeti.RelativeDisplayFrame.comap_frobenius_eq`: the Frobenius fixes every maximal ideal,
  `σ⁻¹ 𝔪 = 𝔪`.
* `TauCeti.RelativeDisplayFrame.constant_toDisplayFrame`: `toDisplayFrame` keeps the frame
  constant.

## References

* T. Ahsendorf, C. Cheng and T. Zink, *`O`-displays and `π`-divisible formal `O`-modules*,
  J. Algebra 457 (2016), §3.
* A. Mihatsch, *Relative unitary RZ-spaces and the arithmetic fundamental lemma*,
  [arXiv:1611.06520v2](https://arxiv.org/pdf/1611.06520v2), Part III, §11.1,
  Definition 11.1 and the paragraph after it, pp. 41–42.
-/

public section

universe u v w x

namespace TauCeti

/-- An *`O`-frame* structure on an `O`-algebra `S` and an ideal `I`, for an element `π ∈ O` and a
natural number `q`: an `O`-algebra endomorphism `σ` of `S` lifting the `q`-power map modulo `π`,
and a `σ`-semilinear map `σ₁ : I → S` (the *divided Frobenius*) whose image generates the unit
ideal, such that `I + π S` lies in the Jacobson radical of `S` (Ahsendorf–Cheng–Zink, §3). Fixing
`S` and `I` as parameters makes the structure determined by `σ` and `σ₁`
(`TauCeti.RelativeDisplayFrame.ext`). -/
structure RelativeDisplayFrame {O : Type u} [CommRing O] (π : O) (q : ℕ) {S : Type v}
    [CommRing S] [Algebra O S] (I : Ideal S) where
  /-- The Frobenius lift `σ : S → S`, an `O`-algebra endomorphism. -/
  frobenius : S →ₐ[O] S
  /-- The divided Frobenius `σ₁ : I → S`, semilinear over `σ`. -/
  divFrobenius : I →ₛₗ[(frobenius : S →+* S)] S
  /-- `σ` lifts the `q`-power map modulo `π`. -/
  dvd_frobenius_sub_pow (s : S) : algebraMap O S π ∣ frobenius s - s ^ q
  /-- `I + π S` lies in the Jacobson radical of `S`. -/
  sup_span_le_jacobson : I ⊔ Ideal.span {algebraMap O S π} ≤ Ring.jacobson S
  /-- The image of `σ₁` generates the unit ideal of `S`. -/
  span_range_divFrobenius : Ideal.span (Set.range divFrobenius) = ⊤

namespace RelativeDisplayFrame

variable {O : Type u} [CommRing O] {π : O} {q : ℕ} {S : Type v} [CommRing S] [Algebra O S]
  {I : Ideal S} (F : RelativeDisplayFrame π q I)

/-- Two `O`-frame structures on `(S, I)` with the same Frobenius and divided Frobenius are
equal. -/
@[ext]
theorem ext {G : RelativeDisplayFrame π q I} (h : F.frobenius = G.frobenius)
    (h₁ : ∀ a, F.divFrobenius a = G.divFrobenius a) : F = G := by
  obtain ⟨σ, σ₁, _, _, _⟩ := F
  obtain ⟨τ, τ₁, _, _, _⟩ := G
  obtain rfl : σ = τ := h
  obtain rfl : σ₁ = τ₁ := LinearMap.ext h₁
  rfl

/-- `σ₁ (s • a) = σ s * σ₁ a`. -/
theorem divFrobenius_smul (s : S) (a : I) :
    F.divFrobenius (s • a) = F.frobenius s * F.divFrobenius a :=
  F.divFrobenius.map_smulₛₗ s a

/-- The ideal of an `O`-frame lies in the Jacobson radical. -/
theorem ideal_le_jacobson (F : RelativeDisplayFrame π q I) : I ≤ Ring.jacobson S :=
  le_sup_left.trans F.sup_span_le_jacobson

/-- The image of `π` lies in the Jacobson radical of the ring of an `O`-frame. -/
theorem algebraMap_mem_jacobson (F : RelativeDisplayFrame π q I) :
    algebraMap O S π ∈ Ring.jacobson S :=
  F.sup_span_le_jacobson (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))

/-- The Frobenius of an `O`-frame fixes every maximal ideal: `σ⁻¹ 𝔪 = 𝔪`, since `π ∈ 𝔪` and
`σ s ≡ s ^ q` modulo `π`. -/
theorem comap_frobenius_eq (m : Ideal S) [m.IsMaximal] :
    m.comap (F.frobenius : S →+* S) = m := by
  have hπ : algebraMap O S π ∈ m := Ring.jacobson_le_of_isMaximal m F.algebraMap_mem_jacobson
  have hmem (s : S) : F.frobenius s - s ^ q ∈ m := by
    obtain ⟨c, hc⟩ := F.dvd_frobenius_sub_pow s
    exact hc ▸ m.mul_mem_right c hπ
  rcases q.eq_zero_or_pos with rfl | hq
  · exact (Ideal.IsMaximal.ne_top ‹_› <|
      m.eq_top_iff_one.2 (by simpa using m.neg_mem (hmem 0))).elim
  · refine (Ideal.IsMaximal.eq_of_le ‹_› (Ideal.comap_ne_top _ (Ideal.IsMaximal.ne_top ‹_›))
      fun s hs ↦ ?_).symm
    simpa using m.add_mem (hmem s) (m.pow_mem_of_mem hs q hq)

/-- An element of an `S`-module is determined by its multiples by the values of `σ₁`, because
these values generate the unit ideal. -/
theorem eq_of_forall_divFrobenius_smul_eq {M : Type w} [AddCommMonoid M] [Module S M] {m m' : M}
    (h : ∀ a : I, F.divFrobenius a • m = F.divFrobenius a • m') : m = m' :=
  Submodule.eq_of_forall_smul_eq_of_span_eq_top F.span_range_divFrobenius
    (Set.forall_mem_range.mpr h)

/-- There is a unique `θ` with `σ a = θ * σ₁ a` for every `a ∈ I`. -/
theorem existsUnique_constant :
    ∃! θ : S, ∀ a : I, F.frobenius a = θ * F.divFrobenius a :=
  F.divFrobenius.existsUnique_eq_mul_of_span_range_eq_top F.span_range_divFrobenius

/-- The *frame constant* `θ ∈ S`, the unique element with `σ a = θ * σ₁ a` for every `a ∈ I`
(`TauCeti.RelativeDisplayFrame.frobenius_eq_constant_mul`,
`TauCeti.RelativeDisplayFrame.eq_constant_iff`). -/
noncomputable def constant : S :=
  F.existsUnique_constant.exists.choose

/-- The frame constant satisfies `σ a = θ * σ₁ a` for every `a ∈ I`. -/
theorem frobenius_eq_constant_mul (a : I) : F.frobenius a = F.constant * F.divFrobenius a :=
  F.existsUnique_constant.exists.choose_spec a

/-- The frame constant is the unique `θ` with `σ a = θ * σ₁ a` for every `a ∈ I`. -/
theorem eq_constant_iff {θ : S} :
    θ = F.constant ↔ ∀ a : I, F.frobenius a = θ * F.divFrobenius a :=
  ⟨fun h ↦ h ▸ F.frobenius_eq_constant_mul, fun h ↦
    F.existsUnique_constant.unique h F.frobenius_eq_constant_mul⟩

/-- A *`u`-homomorphism* of `O`-frames `(S, I, σ, σ₁) → (S', I', σ', σ₁')`, for a unit `u` of
`S'`: an `O`-algebra map `α : S → S'` with `α I ⊆ I'`, `α ∘ σ = σ' ∘ α` and
`σ₁' (α a) = u * α (σ₁ a)` for `a ∈ I`. It is *strict* when `u = 1`. -/
structure Hom {S' : Type w} [CommRing S'] [Algebra O S'] {I' : Ideal S'}
    (F : RelativeDisplayFrame π q I) (F' : RelativeDisplayFrame π q I') (u : S'ˣ)
    extends S →ₐ[O] S' where
  /-- `α` carries `I` into `I'`. -/
  map_mem' : ∀ a ∈ I, toAlgHom a ∈ I'
  /-- `α ∘ σ = σ' ∘ α`. -/
  map_frobenius' (s : S) : toAlgHom (F.frobenius s) = F'.frobenius (toAlgHom s)
  /-- `σ₁' ∘ α = u * (α ∘ σ₁)` on `I`. -/
  map_divFrobenius' (a : I) :
    F'.divFrobenius ⟨toAlgHom a, map_mem' a a.property⟩ = u * toAlgHom (F.divFrobenius a)

namespace Hom

variable {F} {S' : Type w} [CommRing S'] [Algebra O S'] {I' : Ideal S'}
  {F' : RelativeDisplayFrame π q I'} {S'' : Type x} [CommRing S''] [Algebra O S'']
  {I'' : Ideal S''} {F'' : RelativeDisplayFrame π q I''} {u : S'ˣ} {v : S''ˣ}

instance : FunLike (Hom F F' u) S S' where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨_, _⟩, _⟩, _, _, _⟩ := f
    obtain ⟨⟨⟨_, _⟩, _⟩, _, _, _⟩ := g
    congr
    exact DFunLike.coe_injective h

instance : AlgHomClass (Hom F F' u) O S S' where
  map_add f := f.map_add'
  map_mul f := f.map_mul'
  map_zero f := f.map_zero'
  map_one f := f.map_one'
  commutes f := f.commutes'

@[simp]
theorem coe_toAlgHom (f : Hom F F' u) : ⇑f.toAlgHom = f :=
  (rfl)

@[simp]
theorem coe_mk (f : S →ₐ[O] S') (h₁ h₂ h₃) : ⇑(Hom.mk f h₁ h₂ h₃ : Hom F F' u) = f :=
  (rfl)

@[ext]
theorem ext {f g : Hom F F' u} (h : ∀ s, f s = g s) : f = g :=
  DFunLike.ext _ _ h

theorem map_mem (f : Hom F F' u) {a : S} (ha : a ∈ I) : f a ∈ I' :=
  f.map_mem' a ha

theorem le_comap (f : Hom F F' u) : I ≤ I'.comap (f : S →+* S') :=
  fun _ ↦ f.map_mem

@[simp]
theorem map_frobenius (f : Hom F F' u) (s : S) : f (F.frobenius s) = F'.frobenius (f s) :=
  f.map_frobenius' s

/-- A `u`-homomorphism `f` satisfies `σ' ∘ f = f ∘ σ` as ring homomorphisms. -/
theorem frobenius_comp (f : Hom F F' u) :
    (F'.frobenius : S' →+* S').comp (f : S →+* S') =
      (f : S →+* S').comp (F.frobenius : S →+* S) :=
  RingHom.ext fun s ↦ (f.map_frobenius s).symm

theorem map_divFrobenius (f : Hom F F' u) (a : I) :
    F'.divFrobenius ⟨f a, f.map_mem a.property⟩ = u * f (F.divFrobenius a) :=
  f.map_divFrobenius' a

/-- A `u`-homomorphism carries the frame constant `θ` to `u * θ'`. -/
@[simp]
theorem map_constant (f : Hom F F' u) : f F.constant = u * F'.constant :=
  (f : S →+* S').map_eq_mul_of_span_range_eq_top F.span_range_divFrobenius (fun _ ↦ f.map_mem)
    f.map_frobenius f.map_divFrobenius F.frobenius_eq_constant_mul F'.frobenius_eq_constant_mul

/-- A `u`-homomorphism as a `u'`-homomorphism, for `u = u'`; the underlying map is unchanged
(`TauCeti.RelativeDisplayFrame.Hom.coe_copyUnit`). -/
def copyUnit (f : Hom F F' u) {u' : S'ˣ} (h : u = u') : Hom F F' u' where
  toAlgHom := f.toAlgHom
  map_mem' := f.map_mem'
  map_frobenius' := f.map_frobenius'
  map_divFrobenius' a := h ▸ f.map_divFrobenius' a

@[simp]
theorem coe_copyUnit (f : Hom F F' u) {u' : S'ˣ} (h : u = u') : ⇑(f.copyUnit h) = f :=
  (rfl)

variable (F) in
/-- The identity strict homomorphism. -/
protected def id : Hom F F 1 where
  toAlgHom := AlgHom.id O S
  map_mem' _ ha := ha
  map_frobenius' _ := rfl
  map_divFrobenius' _ := (one_mul _).symm

variable (F) in
@[simp]
theorem id_apply (s : S) : Hom.id F s = s :=
  (rfl)

/-- The composite of a `v`-homomorphism `g` and a `u`-homomorphism `f` is a
`v * g u`-homomorphism. -/
def comp (g : Hom F' F'' v) (f : Hom F F' u) :
    Hom F F'' (v * Units.map (g.toAlgHom : S' →* S'') u) where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_mem' _ ha := g.map_mem (f.map_mem ha)
  map_frobenius' s := by simp
  map_divFrobenius' a := by
    have h := g.map_divFrobenius ⟨f a, f.map_mem a.property⟩
    simp only [map_divFrobenius, map_mul] at h
    simp [h, mul_assoc]

@[simp]
theorem comp_apply (g : Hom F' F'' v) (f : Hom F F' u) (s : S) : g.comp f s = g (f s) :=
  (rfl)

/-- Composition with the identity on the right, up to the unit `u * f 1 = u`. -/
@[simp]
theorem comp_id (f : Hom F F' u) : (f.comp (Hom.id F)).copyUnit (by simp) = f :=
  (rfl)

/-- Composition with the identity on the left, up to the unit `1 * u = u`. -/
@[simp]
theorem id_comp (f : Hom F F' u) : ((Hom.id F').comp f).copyUnit (by ext; simp) = f :=
  (rfl)

/-- Composition is associative, up to the equality of the two composite units. -/
theorem comp_assoc {S''' : Type*} [CommRing S'''] [Algebra O S'''] {I''' : Ideal S'''}
    {F''' : RelativeDisplayFrame π q I'''} {w : S'''ˣ} (h : Hom F'' F''' w) (g : Hom F' F'' v)
    (f : Hom F F' u) :
    ((h.comp g).comp f).copyUnit (by ext; simp [mul_assoc]) = h.comp (g.comp f) :=
  (rfl)

/-- The composite of two strict homomorphisms, as a strict homomorphism. -/
def compStrict (g : Hom F' F'' 1) (f : Hom F F' 1) : Hom F F'' 1 :=
  (g.comp f).copyUnit (by simp)

@[simp]
theorem compStrict_apply (g : Hom F' F'' 1) (f : Hom F F' 1) (s : S) :
    g.compStrict f s = g (f s) :=
  (rfl)

@[simp]
theorem compStrict_id (f : Hom F F' 1) : f.compStrict (Hom.id F) = f :=
  (rfl)

@[simp]
theorem id_compStrict (f : Hom F F' 1) : (Hom.id F').compStrict f = f :=
  (rfl)

theorem compStrict_assoc {S''' : Type*} [CommRing S'''] [Algebra O S'''] {I''' : Ideal S'''}
    {F''' : RelativeDisplayFrame π q I'''} (h : Hom F'' F''' 1) (g : Hom F' F'' 1)
    (f : Hom F F' 1) : (h.compStrict g).compStrict f = h.compStrict (g.compStrict f) :=
  (rfl)

end Hom

section FrobeniusLift

/-- The `O`-frame `(S, π S, σ, σ₁)` with `σ₁ (π a) = σ a`, for an `O`-algebra `S` in which the image
of `π` is a non-zero-divisor lying in the Jacobson radical and an `O`-algebra endomorphism `σ`
lifting the `q`-power map modulo `π`. Its frame constant is `π`
(`TauCeti.RelativeDisplayFrame.constant_ofFrobeniusLift`). -/
noncomputable def ofFrobeniusLift (hπ : IsRegular (algebraMap O S π))
    (hjac : algebraMap O S π ∈ Ring.jacobson S) (σ : S →ₐ[O] S)
    (hσ : ∀ s, algebraMap O S π ∣ σ s - s ^ q) :
    RelativeDisplayFrame π q (Ideal.span {algebraMap O S π}) where
  frobenius := σ
  divFrobenius := (σ : S →+* S).divSpanSingleton hπ.right
  dvd_frobenius_sub_pow := hσ
  sup_span_le_jacobson := by
    rwa [sup_idem, Ideal.span_le, Set.singleton_subset_iff]
  span_range_divFrobenius := (σ : S →+* S).span_range_divSpanSingleton hπ.right

variable (hπ : IsRegular (algebraMap O S π)) (hjac : algebraMap O S π ∈ Ring.jacobson S)
  (σ : S →ₐ[O] S) (hσ : ∀ s, algebraMap O S π ∣ σ s - s ^ q)

@[simp]
theorem ofFrobeniusLift_frobenius : (ofFrobeniusLift hπ hjac σ hσ).frobenius = σ :=
  (rfl)

/-- The divided Frobenius of `ofFrobeniusLift` divides by `π` and then applies `σ`. -/
theorem ofFrobeniusLift_divFrobenius_apply (x : Ideal.span {algebraMap O S π}) :
    (ofFrobeniusLift hπ hjac σ hσ).divFrobenius x =
      σ ((LinearEquiv.toSpanSingletonOfInjective (algebraMap O S π) hπ.right).symm x) :=
  (σ : S →+* S).divSpanSingleton_apply hπ.right x

/-- The divided Frobenius of `ofFrobeniusLift` sends `π a` to `σ a`. -/
@[simp]
theorem ofFrobeniusLift_divFrobenius_algebraMap_mul (a : S) :
    (ofFrobeniusLift hπ hjac σ hσ).divFrobenius
      ⟨algebraMap O S π * a, Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self _)⟩ = σ a :=
  (σ : S →+* S).divSpanSingleton_mul hπ.right a

/-- The divided Frobenius of `ofFrobeniusLift` is determined by `π σ₁ x = σ x`. -/
theorem algebraMap_mul_ofFrobeniusLift_divFrobenius (x : Ideal.span {algebraMap O S π}) :
    algebraMap O S π * (ofFrobeniusLift hπ hjac σ hσ).divFrobenius x = σ x :=
  (congrArg (· * _) (σ.commutes π).symm).trans ((σ : S →+* S).mul_divSpanSingleton hπ.right x)

/-- The frame constant of `ofFrobeniusLift` is `π`. -/
@[simp]
theorem constant_ofFrobeniusLift :
    (ofFrobeniusLift hπ hjac σ hσ).constant = algebraMap O S π :=
  ((eq_constant_iff _).mpr fun x ↦ by
    rw [algebraMap_mul_ofFrobeniusLift_divFrobenius, ofFrobeniusLift_frobenius]).symm

end FrobeniusLift

section DisplayFrame

variable {p : ℕ}

/-- An `O`-frame for which `π` is `p` in `S` and `q = p` is a frame in the sense of
`TauCeti.DisplayFrame`, with the same Frobenius and divided Frobenius. -/
def toDisplayFrame (F : RelativeDisplayFrame π p I) (hπ : algebraMap O S π = p) :
    DisplayFrame p I where
  frobenius := F.frobenius
  divFrobenius := F.divFrobenius
  isFrobeniusLift := ⟨fun s ↦ hπ ▸ F.dvd_frobenius_sub_pow s⟩
  sup_span_le_jacobson := hπ ▸ F.sup_span_le_jacobson
  span_range_divFrobenius := F.span_range_divFrobenius

variable (F : RelativeDisplayFrame π p I) (hπ : algebraMap O S π = p)

@[simp]
theorem toDisplayFrame_frobenius : (F.toDisplayFrame hπ).frobenius = F.frobenius :=
  (rfl)

@[simp]
theorem toDisplayFrame_divFrobenius (a : I) :
    (F.toDisplayFrame hπ).divFrobenius a = F.divFrobenius a :=
  (rfl)

/-- The frame constant of `toDisplayFrame` is that of the `O`-frame. -/
@[simp]
theorem constant_toDisplayFrame : (F.toDisplayFrame hπ).constant = F.constant :=
  ((DisplayFrame.eq_constant_iff _).mpr F.frobenius_eq_constant_mul).symm

variable {F} in
/-- A strict homomorphism of `O`-frames is a strict homomorphism of the frames
`toDisplayFrame`. -/
def Hom.toDisplayFrameHom {S' : Type w} [CommRing S'] [Algebra O S'] {I' : Ideal S'}
    {F' : RelativeDisplayFrame π p I'} (f : Hom F F' 1) (hπ' : algebraMap O S' π = p) :
    DisplayFrame.Hom (F.toDisplayFrame hπ) (F'.toDisplayFrame hπ') where
  toRingHom := f
  map_mem' _ ha := f.map_mem ha
  map_frobenius' := f.map_frobenius
  map_divFrobenius' a := (f.map_divFrobenius a).trans (one_mul _)

variable {F} in
@[simp]
theorem Hom.coe_toDisplayFrameHom {S' : Type w} [CommRing S'] [Algebra O S'] {I' : Ideal S'}
    {F' : RelativeDisplayFrame π p I'} (f : Hom F F' 1) (hπ' : algebraMap O S' π = p) :
    ⇑(f.toDisplayFrameHom hπ hπ') = f :=
  (rfl)

end DisplayFrame

end RelativeDisplayFrame

namespace DisplayFrame

variable {p : ℕ} {S : Type v} [CommRing S] {I : Ideal S}

/-- A frame `(S, I, φ, φ₁)` as a `ℤ`-frame for `π = p` and `q = p`, with the same Frobenius and
divided Frobenius. Its inverse is `TauCeti.RelativeDisplayFrame.toDisplayFrame`
(`TauCeti.DisplayFrame.equivRelativeDisplayFrame`), so the `O`-frame API, such as windows and
`u`-homomorphisms, applies to frames. -/
def toRelativeDisplayFrame (F : DisplayFrame p I) : RelativeDisplayFrame (p : ℤ) p I where
  frobenius := F.frobenius.toIntAlgHom
  divFrobenius := F.divFrobenius
  dvd_frobenius_sub_pow s := by simpa using F.isFrobeniusLift.dvd_sub_pow s
  sup_span_le_jacobson := by simpa using F.sup_span_le_jacobson
  span_range_divFrobenius := F.span_range_divFrobenius

variable (F : DisplayFrame p I)

@[simp]
theorem toRelativeDisplayFrame_frobenius :
    F.toRelativeDisplayFrame.frobenius = F.frobenius.toIntAlgHom :=
  (rfl)

@[simp]
theorem toRelativeDisplayFrame_divFrobenius (a : I) :
    F.toRelativeDisplayFrame.divFrobenius a = F.divFrobenius a :=
  (rfl)

/-- The frame constant of `toRelativeDisplayFrame` is that of the frame. -/
@[simp]
theorem constant_toRelativeDisplayFrame : F.toRelativeDisplayFrame.constant = F.constant :=
  ((RelativeDisplayFrame.eq_constant_iff _).mpr F.frobenius_eq_constant_mul).symm

variable (p I) in
/-- Frames on `(S, I)` are the `ℤ`-frames on `(S, I)` for `π = p` and `q = p`. -/
def equivRelativeDisplayFrame : DisplayFrame p I ≃ RelativeDisplayFrame (p : ℤ) p I where
  toFun := toRelativeDisplayFrame
  invFun F := F.toDisplayFrame (by simp)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivRelativeDisplayFrame_apply :
    equivRelativeDisplayFrame p I F = F.toRelativeDisplayFrame :=
  (rfl)

@[simp]
theorem equivRelativeDisplayFrame_symm_apply (F : RelativeDisplayFrame (p : ℤ) p I) :
    (equivRelativeDisplayFrame p I).symm F = F.toDisplayFrame (by simp) :=
  (rfl)

variable {F} in
/-- A strict homomorphism of frames is a strict homomorphism of the `ℤ`-frames
`toRelativeDisplayFrame`. -/
def Hom.toRelativeDisplayFrameHom {S' : Type w} [CommRing S'] {I' : Ideal S'}
    {F' : DisplayFrame p I'} (f : Hom F F') :
    RelativeDisplayFrame.Hom F.toRelativeDisplayFrame F'.toRelativeDisplayFrame 1 where
  toAlgHom := (f : S →+* S').toIntAlgHom
  map_mem' _ ha := f.map_mem ha
  map_frobenius' := f.map_frobenius
  map_divFrobenius' a := (f.map_divFrobenius a).trans (one_mul _).symm

variable {F} in
@[simp]
theorem Hom.coe_toRelativeDisplayFrameHom {S' : Type w} [CommRing S'] {I' : Ideal S'}
    {F' : DisplayFrame p I'} (f : Hom F F') : ⇑f.toRelativeDisplayFrameHom = f :=
  (rfl)

end DisplayFrame

end TauCeti
