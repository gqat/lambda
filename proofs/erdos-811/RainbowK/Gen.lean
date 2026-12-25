/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Gonzalo Olivares Velázquez.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

The lift and balance lemmas generalise the K₄ proof of GurdjieffTrader/lean-aportes
(commit e73fa555), LeanAportes/Erdos811/Solution.lean, from q = 4 to any q.
-/
module

public import RainbowK.Defs

@[expose] public section

/-! Generic machinery: a checked search for rainbow cliques in a table colouring, and the
product lift that turns one balanced colouring with no rainbow `K_q` into infinitely many. -/

open Filter SimpleGraph

namespace Rainbow811

/-! ### The search -/

/-- `nd l` holds when the list `l` has no repeated entry. -/
def nd : List ℕ → Bool
  | [] => true
  | x :: xs => !xs.contains x && nd xs

lemma nd_iff : ∀ l : List ℕ, nd l = true ↔ l.Nodup
  | [] => by simp [nd]
  | x :: xs => by simp [nd, nd_iff xs]

/-- The colours of the edges from the vertices `vs` to a new vertex `w`. -/
def new (t : ℕ → ℕ → ℕ) (vs : List ℕ) (w : ℕ) : List ℕ := vs.map fun v => t v w

/-- The colours of the edges met when the vertices `ws` are added one by one to `vs`. -/
def ext (t : ℕ → ℕ → ℕ) : List ℕ → List ℕ → List ℕ
  | _, [] => []
  | vs, w :: ws => new t vs w ++ ext t (vs ++ [w]) ws

/-- `ok t B k vs cs` is `true` when no `k` further vertices below `B` extend the clique `vs`,
whose edge colours are `cs`, to a clique with all edge colours distinct. It prunes as soon as a
colour repeats. -/
def ok (t : ℕ → ℕ → ℕ) (B : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | k + 1, vs, cs => (List.range B).all fun w =>
      vs.contains w || (!nd (cs ++ new t vs w) || ok t B k (vs ++ [w]) (cs ++ new t vs w))

theorem ok_sound (t : ℕ → ℕ → ℕ) (B : ℕ) : ∀ (k : ℕ) (vs cs ws : List ℕ),
    ok t B k vs cs = true → ws.length = k → (∀ w ∈ ws, w < B) → (vs ++ ws).Nodup →
      (cs ++ ext t vs ws).Nodup → False
  | 0, _, _, _, h, _, _, _, _ => by simp [ok] at h
  | k + 1, _, _, [], _, hl, _, _, _ => by simp at hl
  | k + 1, vs, cs, w :: ws, h, hl, hB, hnd, hc => by
    simp only [ok, List.all_eq_true, List.mem_range] at h
    have hw := h w (hB w (by simp))
    have hnot : w ∉ vs := by
      intro hm
      rw [List.nodup_append] at hnd
      exact hnd.2.2 w hm w (by simp) rfl
    have hc' : (cs ++ new t vs w ++ ext t (vs ++ [w]) ws).Nodup := by
      simpa [ext, List.append_assoc] using hc
    have hpre : nd (cs ++ new t vs w) = true := (nd_iff _).2 hc'.of_append_left
    have hcont : vs.contains w = false := by simpa using hnot
    rw [hcont, hpre] at hw
    simp only [Bool.false_or, Bool.not_true] at hw
    exact ok_sound t B k (vs ++ [w]) _ ws hw (by simpa using hl)
      (fun x hx => hB x (by simp [hx])) (by simpa using hnd) hc'

/-! ### Cliques and colourings -/

/-- The pairs `(i, j)` with `i < j` in `Fin q`, grouped by `j`. -/
def pairs (q : ℕ) : List (Fin q × Fin q) :=
  (List.finRange q).flatMap fun j => ((List.finRange q).filter fun i => i < j).map fun i => (i, j)

lemma mem_pairs {q : ℕ} {p : Fin q × Fin q} : p ∈ pairs q ↔ p.1 < p.2 := by
  rcases p with ⟨i, j⟩
  simp [pairs]

variable {m : ℕ}

/-- `col` has no rainbow `K_q`: the edge colours of every `q` distinct vertices repeat. -/
def Libre {V : Type*} (q : ℕ) (col : V → V → Fin m) : Prop :=
  ∀ f : Fin q → V, Function.Injective f → ¬ ((pairs q).map fun p => col (f p.1) (f p.2)).Nodup

/-- Every vertex sees `(|V| - 1)/m` edges of each colour. -/
def Bal {V : Type*} [Fintype V] [DecidableEq V] (col : V → V → Fin m) : Prop :=
  ∀ (i : Fin m) (v : V),
    (Finset.univ.filter fun w => w ≠ v ∧ col v w = i).card = (Fintype.card V - 1) / m

variable {B : ℕ} (base : Fin B → Fin B → Fin m)

/-- The colouring of `Fin B × V`: the base colour when the first coordinates differ, the colour
of `col` when they agree. -/
def lift {V : Type*} [DecidableEq V] (col : V → V → Fin m) (p r : Fin B × V) : Fin m :=
  if p.1 = r.1 then col p.2 r.2 else base p.1 r.1

lemma lift_symm (hbs : ∀ a b, base a b = base b a) {V : Type*} [DecidableEq V]
    (col : V → V → Fin m) (hs : ∀ x y, col x y = col y x) (p r : Fin B × V) :
    lift base col p r = lift base col r p := by
  unfold lift
  by_cases h : p.1 = r.1
  · simp [h, hs]
  · simp [h, Ne.symm h, hbs]

lemma lift_libre {q : ℕ} (hbs : ∀ a b, base a b = base b a) (hb : Libre q base)
    {V : Type*} [DecidableEq V] (col : V → V → Fin m) (hs : ∀ x y, col x y = col y x)
    (hV : Libre q col) : Libre q (lift base col) := by
  intro f hf hN
  by_cases hall : ∀ i j, (f i).1 = (f j).1
  · have hinj : Function.Injective fun i => (f i).2 := by
      intro i j h
      exact hf (Prod.ext (hall i j) h)
    apply hV _ hinj
    have heq : ((pairs q).map fun p => lift base col (f p.1) (f p.2)) =
        (pairs q).map fun p => col (f p.1).2 (f p.2).2 := by
      apply List.map_congr_left
      intro p _
      simp [lift, hall p.1 p.2]
    rwa [heq] at hN
  · by_cases hinj1 : Function.Injective fun i => (f i).1
    · apply hb _ hinj1
      have heq : ((pairs q).map fun p => lift base col (f p.1) (f p.2)) =
          (pairs q).map fun p => base (f p.1).1 (f p.2).1 := by
        apply List.map_congr_left
        intro p hp
        have hlt := mem_pairs.1 hp
        have hne : (f p.1).1 ≠ (f p.2).1 := fun h => (ne_of_lt hlt) (hinj1 h)
        simp [lift, hne]
      rwa [heq] at hN
    · simp only [Function.Injective, not_forall] at hinj1
      obtain ⟨i, j, hij1, hne⟩ := hinj1
      push Not at hall
      obtain ⟨k0, l0, hkl⟩ := hall
      obtain ⟨k, hk⟩ : ∃ k, (f k).1 ≠ (f i).1 := by
        by_cases h : (f k0).1 = (f i).1
        · exact ⟨l0, fun h' => hkl (h.trans h'.symm)⟩
        · exact ⟨k0, h⟩
      have hki : k ≠ i := by rintro rfl; exact hk rfl
      have hkj : k ≠ j := by rintro rfl; exact hk hij1.symm
      let P : Fin q → Fin q → Fin q × Fin q := fun a b => if a < b then (a, b) else (b, a)
      have hmem : ∀ a b, a ≠ b → P a b ∈ pairs q := by
        intro a b hab
        rw [mem_pairs]
        simp only [P]
        split_ifs with h
        · exact h
        · exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm hab)
      have hcol : ∀ a b, (fun p : Fin q × Fin q => lift base col (f p.1) (f p.2)) (P a b) =
          lift base col (f a) (f b) := by
        intro a b
        simp only [P]
        split_ifs
        · rfl
        · exact lift_symm base hbs col hs _ _
      have hik : lift base col (f i) (f k) = lift base col (f j) (f k) := by
        have h1 : (f i).1 ≠ (f k).1 := Ne.symm hk
        have h2 : (f j).1 ≠ (f k).1 := by rw [← hij1]; exact h1
        simp [lift, h2, hij1]
      have hP := List.inj_on_of_nodup_map hN (hmem i k hki.symm) (hmem j k hkj.symm)
        ((hcol i k).trans (hik.trans (hcol j k).symm))
      simp only [P] at hP
      split_ifs at hP <;> simp_all [Prod.ext_iff]

lemma lift_bal (d : ℕ)
    (hbb : ∀ (a : Fin B) (i : Fin m), (Finset.univ.filter fun b => b ≠ a ∧ base a b = i).card = d)
    (harith : ∀ n : ℕ, n % m = 1 → d * n + (n - 1) / m = (B * n - 1) / m)
    {V : Type*} [Fintype V] [DecidableEq V] (col : V → V → Fin m) (hV : Bal col)
    (hmod : Fintype.card V % m = 1) : Bal (lift base col) := by
  rintro i ⟨a, u⟩
  have hsplit : (Finset.univ.filter fun w : Fin B × V => w ≠ (a, u) ∧ lift base col (a, u) w = i) =
      (Finset.univ.filter fun b => b ≠ a ∧ base a b = i) ×ˢ (Finset.univ : Finset V) ∪
      (Finset.univ.filter fun y => y ≠ u ∧ col u y = i).map (Function.Embedding.sectR a V) := by
    ext ⟨b, y⟩
    by_cases h : a = b
    · subst h
      simp [lift]
    · simp [lift, h, Ne.symm h]
  have hdisj : Disjoint
      ((Finset.univ.filter fun b => b ≠ a ∧ base a b = i) ×ˢ (Finset.univ : Finset V))
      ((Finset.univ.filter fun y => y ≠ u ∧ col u y = i).map (Function.Embedding.sectR a V)) := by
    rw [Finset.disjoint_left]
    rintro ⟨b, y⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.sectR_apply, Prod.mk.injEq] at h2
    obtain ⟨_, _, rfl, _⟩ := h2
    exact h1.1.1 rfl
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_map, hV,
    hbb, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  exact harith _ hmod

lemma transporta {W V : Type*} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V] {q : ℕ}
    (e : W ≃ V) (col : V → V → Fin m) (hs : ∀ x y, col x y = col y x) (hb : Bal col)
    (hl : Libre q col) :
    (∀ x y, col (e x) (e y) = col (e y) (e x)) ∧ Bal (fun x y => col (e x) (e y)) ∧
      Libre q (fun x y => col (e x) (e y)) := by
  refine ⟨fun x y => hs _ _, ?_, ?_⟩
  · intro i v
    rw [Fintype.card_congr e, ← hb i (e v)]
    apply Finset.card_equiv e
    intro w
    simp
  · intro f hf
    exact hl (e ∘ f) (e.injective.comp hf)

lemma existe {q : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) (hBm : B % m = 1) (d : ℕ)
    (hbs : ∀ a b, base a b = base b a) (hbl : Libre q base)
    (hbb : ∀ (a : Fin B) (i : Fin m), (Finset.univ.filter fun b => b ≠ a ∧ base a b = i).card = d)
    (harith : ∀ n : ℕ, n % m = 1 → d * n + (n - 1) / m = (B * n - 1) / m) (k : ℕ) :
    ∃ col : Fin (B ^ k) → Fin (B ^ k) → Fin m,
      (∀ x y, col x y = col y x) ∧ Bal col ∧ Libre q col := by
  have uno : ∀ x y : Fin (B ^ 0), x = y := by
    intro x y
    ext
    have hx : x.1 < 1 := by simpa using x.2
    have hy : y.1 < 1 := by simpa using y.2
    omega
  induction k with
  | zero =>
    refine ⟨fun _ _ => ⟨0, by omega⟩, fun _ _ => rfl, ?_, ?_⟩
    · intro i v
      have h0 : (B ^ 0 - 1) / m = 0 := by simp
      rw [Fintype.card_fin, h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ h
      exact h.1 (uno w v)
    · intro f hf
      have h01 : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩ := by simp
      exact absurd (hf (uno _ _)) h01
  | succ k ih =>
    obtain ⟨col, hs, hb, hl⟩ := ih
    have hmod : Fintype.card (Fin (B ^ k)) % m = 1 := by
      rw [Fintype.card_fin, Nat.pow_mod, hBm, one_pow, Nat.mod_eq_of_lt (by omega)]
    let e : Fin (B ^ (k + 1)) ≃ Fin B × Fin (B ^ k) :=
      (finCongr (pow_succ' B k)).trans finProdFinEquiv.symm
    exact ⟨_, transporta e (lift base col) (lift_symm base hbs col hs)
      (lift_bal base d hbb harith col hb hmod) (lift_libre base hbs hbl col hs hl)⟩


open Erdos811 in
/-- A balanced colouring of `K_B` with `m = e(K_q)` colours and no rainbow `K_q`, lifted to
`K_{B^k}` for every `k`, shows that `K_q` does not have the rainbow property. -/
theorem not_rainbow_of {q d : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) (hB : 2 ≤ B) (hBm : B % m = 1)
    (hE : (⊤ : SimpleGraph (Fin q)).edgeSet.ncard = m) (hpn : (pairs q).Nodup)
    (hbs : ∀ a b, base a b = base b a) (hbl : Libre q base)
    (hbb : ∀ (a : Fin B) (i : Fin m), (Finset.univ.filter fun b => b ≠ a ∧ base a b = i).card = d)
    (harith : ∀ n : ℕ, n % m = 1 → d * n + (n - 1) / m = (B * n - 1) / m) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  intro h
  unfold HasRainbowProperty at h
  rw [hE] at h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  obtain ⟨col, hs, hb, hl⟩ := existe base hq hm hBm d hbs hbl hbb harith (N + 1)
  let C : TopEdgeLabeling (Fin (B ^ (N + 1))) (Fin m) :=
    EdgeLabeling.mk (fun x y _ => col x y) (fun x y _ => hs y x)
  have hbal : IsBalanced C := by
    intro i v
    have hset : (C.labelGraph i).neighborSet v =
        ↑(Finset.univ.filter fun w => w ≠ v ∧ col v w = i) := by
      ext w
      simp only [C, mem_neighborSet, EdgeLabeling.labelGraph_adj, Finset.coe_filter,
        Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨H, h⟩
        exact ⟨(by simpa using H : v ≠ w).symm, h⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by simpa using Ne.symm h1, h2⟩
    rw [hset, Set.ncard_coe_finset, hb, Fintype.card_fin]
  have hle : N < B ^ (N + 1) := lt_trans (Nat.lt_succ_self N) (Nat.lt_pow_self (by omega))
  have hmod : B ^ (N + 1) ≡ 1 [MOD m] := by
    show B ^ (N + 1) % m = 1 % m
    rw [Nat.pow_mod, hBm, one_pow]
  obtain ⟨f, hf⟩ := hN _ hle.le hmod C hbal
  apply hl f f.injective
  apply List.Nodup.map_on _ hpn
  intro x hx y hy hxy
  have hx' := mem_pairs.1 hx
  have hy' := mem_pairs.1 hy
  let ex : (⊤ : SimpleGraph (Fin q)).edgeSet := ⟨s(x.1, x.2), by simpa using hx'.ne⟩
  let ey : (⊤ : SimpleGraph (Fin q)).edgeSet := ⟨s(y.1, y.2), by simpa using hy'.ne⟩
  have he : ex = ey := hf (show EdgeLabeling.pullback C f.toHom ex = EdgeLabeling.pullback C f.toHom ey from hxy)
  simp only [ex, ey, Subtype.mk.injEq, Sym2.eq_iff] at he
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso
    rw [h1, h2] at hx'
    exact lt_asymm hx' hy'

end Rainbow811

end
