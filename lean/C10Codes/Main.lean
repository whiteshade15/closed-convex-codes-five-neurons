/-
Exclusions du théorème 1 de la note, au niveau des codes : sur les complexes C6, C10 et C15 de Goldrup et Phillipson,
les codes décrits ci-dessous ne sont pas fermés convexes (dans aucun espace normé réel, de dimension quelconque).
Les neurones 1, ..., 5 du texte sont les indices 0, ..., 4 de `Fin 5`.
-/
import C10Codes.Core

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Le mot d'un point : l'ensemble des neurones dont l'ensemble contient le point. -/
noncomputable def word (V : Fin 5 → Set E) (p : E) : Finset (Fin 5) := by
  classical exact Finset.univ.filter (fun i => p ∈ V i)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mem_word (V : Fin 5 → Set E) (p : E) (i : Fin 5) : i ∈ word V p ↔ p ∈ V i := by
  classical simp [word]

/-- `V` réalise le code `C` : les mots non vides de `C` sont exactement les mots non vides des points.
(Le mot vide est laissé libre : c'est la convention « ∅ est toujours dans le code ».) -/
def Realizes (V : Fin 5 → Set E) (C : Set (Finset (Fin 5))) : Prop :=
  ∀ c : Finset (Fin 5), c.Nonempty → (c ∈ C ↔ ∃ p, word V p = c)

/-- Forme générale : cinq rôles u, w, m, n, r qui épuisent les cinq neurones. -/
theorem code_exclusion (V : Fin 5 → Set E) (hc : ∀ i, IsClosed (V i)) (hconv : ∀ i, Convex ℝ (V i))
    (C : Set (Finset (Fin 5))) (hreal : Realizes V C) (u w m n r : Fin 5)
    (hall : ∀ i : Fin 5, i = u ∨ i = w ∨ i = m ∨ i = n ∨ i = r)
    (h1 : ∃ c ∈ C, u ∈ c ∧ w ∈ c)
    (h2 : ∃ c ∈ C, r ∈ c ∧ u ∈ c ∧ m ∈ c)
    (h3 : ∃ c ∈ C, w ∈ c ∧ n ∈ c ∧ m ∈ c)
    (eUWM : ∀ c ∈ C, u ∈ c → w ∈ c → m ∈ c → False)
    (eUWR : ∀ c ∈ C, u ∈ c → w ∈ c → r ∈ c → False)
    (eUNM : ∀ c ∈ C, u ∈ c → n ∈ c → m ∈ c → False)
    (eWNR : ∀ c ∈ C, w ∈ c → n ∈ c → r ∈ c → False)
    (eRNM : ∀ c ∈ C, r ∈ c → n ∈ c → m ∈ c → False)
    (noU : ({u} : Finset (Fin 5)) ∉ C) (noN : ({n} : Finset (Fin 5)) ∉ C) : False := by
  -- un point réalise tout mot non vide du code
  have pt : ∀ c ∈ C, ∀ i, i ∈ c → ∃ p, word V p = c := fun c hcC i hi => (hreal c ⟨i, hi⟩).mp hcC
  -- le mot d'un point de V i est dans le code
  have inC : ∀ z i, z ∈ V i → word V z ∈ C := fun z i hz =>
    (hreal _ ⟨i, (mem_word V z i).mpr hz⟩).mpr ⟨z, rfl⟩
  have single : ∀ (k : Fin 5), ({k} : Finset (Fin 5)) ∉ C → ∀ z ∈ V k, ∃ i, i ≠ k ∧ z ∈ V i := by
    intro k hk z hz
    by_contra hcon
    push Not at hcon
    apply hk
    have : word V z = {k} := by
      ext i
      rw [mem_word, Finset.mem_singleton]
      constructor
      · intro hi; by_contra hne; exact hcon i hne hi
      · rintro rfl; exact hz
    rw [← this]; exact inC z k hz
  refine core_exclusion (V u) (V w) (V m) (V n) (V r) (hc u) (hc w) (hc m) (hc n) (hc r)
    (hconv u) (hconv w) (hconv m) (hconv n) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨c, hcC, hu, hw⟩ := h1
    obtain ⟨p, rfl⟩ := pt c hcC u hu
    exact ⟨p, (mem_word V p u).mp hu, (mem_word V p w).mp hw⟩
  · obtain ⟨c, hcC, hr, hu, hm⟩ := h2
    obtain ⟨p, rfl⟩ := pt c hcC u hu
    exact ⟨p, ⟨(mem_word V p r).mp hr, (mem_word V p u).mp hu⟩, (mem_word V p m).mp hm⟩
  · obtain ⟨c, hcC, hw, hn, hm⟩ := h3
    obtain ⟨p, rfl⟩ := pt c hcC w hw
    exact ⟨p, ⟨(mem_word V p w).mp hw, (mem_word V p n).mp hn⟩, (mem_word V p m).mp hm⟩
  · intro z a b c
    exact eUWM _ (inC z u a) ((mem_word V z u).mpr a) ((mem_word V z w).mpr b) ((mem_word V z m).mpr c)
  · intro z a b c
    exact eUWR _ (inC z u a) ((mem_word V z u).mpr a) ((mem_word V z w).mpr b) ((mem_word V z r).mpr c)
  · intro z a b c
    exact eUNM _ (inC z u a) ((mem_word V z u).mpr a) ((mem_word V z n).mpr b) ((mem_word V z m).mpr c)
  · intro z a b c
    exact eWNR _ (inC z w a) ((mem_word V z w).mpr a) ((mem_word V z n).mpr b) ((mem_word V z r).mpr c)
  · intro z a b c
    exact eRNM _ (inC z r a) ((mem_word V z r).mpr a) ((mem_word V z n).mpr b) ((mem_word V z m).mpr c)
  · intro z hz
    obtain ⟨i, hne, hi⟩ := single u noU z hz
    rcases hall i with h | h | h | h | h
    · exact absurd h hne
    · subst h; exact Or.inr (Or.inl hi)
    · subst h; exact Or.inr (Or.inr (Or.inr hi))
    · subst h; exact Or.inr (Or.inr (Or.inl hi))
    · subst h; exact Or.inl hi
  · intro z hz
    obtain ⟨i, hne, hi⟩ := single n noN z hz
    rcases hall i with h | h | h | h | h
    · subst h; exact Or.inr (Or.inr (Or.inl hi))
    · subst h; exact Or.inr (Or.inl hi)
    · subst h; exact Or.inr (Or.inr (Or.inr hi))
    · exact absurd h hne
    · subst h; exact Or.inl hi

/-- Facettes de Δ(C10) : 134, 135, 234, 245, 12. -/
def facets10 : List (Finset (Fin 5)) := [{0, 2, 3}, {0, 2, 4}, {1, 2, 3}, {1, 3, 4}, {0, 1}]
/-- Facettes de Δ(C6) : 123, 125, 145, 234. -/
def facets6 : List (Finset (Fin 5)) := [{0, 1, 2}, {0, 1, 4}, {0, 3, 4}, {1, 2, 3}]
/-- Facettes de Δ(C15) : 123, 125, 145, 234, 345. -/
def facets15 : List (Finset (Fin 5)) := [{0, 1, 2}, {0, 1, 4}, {0, 3, 4}, {1, 2, 3}, {2, 3, 4}]

/-- C10 : un code de complexe Δ(C10) sans le mot 3 ni le mot 4 n'est pas fermé convexe. -/
theorem C10_exclusion (V : Fin 5 → Set E) (hc : ∀ i, IsClosed (V i)) (hconv : ∀ i, Convex ℝ (V i))
    (C : Set (Finset (Fin 5))) (hreal : Realizes V C)
    (hΔ : ∀ c ∈ C, ∃ F ∈ facets10, c ⊆ F) (hfac : ∀ F ∈ facets10, F ∈ C)
    (no3 : ({2} : Finset (Fin 5)) ∉ C) (no4 : ({3} : Finset (Fin 5)) ∉ C) : False := by
  have nf : ∀ (a b c : Fin 5), (∀ F ∈ facets10, ¬ ({a, b, c} : Finset (Fin 5)) ⊆ F) →
      ∀ d ∈ C, a ∈ d → b ∈ d → c ∈ d → False := by
    intro a b c h d hd ha hb hcc
    obtain ⟨F, hF, hdF⟩ := hΔ d hd
    exact h F hF (fun i hi => hdF (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption))
  -- rôles : U = 3, W = 2, M = 5, N = 4, R = 1
  refine code_exclusion V hc hconv C hreal 2 1 4 3 0 (by decide)
    ⟨{1, 2, 3}, hfac _ (by decide), by decide, by decide⟩
    ⟨{0, 2, 4}, hfac _ (by decide), by decide, by decide, by decide⟩
    ⟨{1, 3, 4}, hfac _ (by decide), by decide, by decide, by decide⟩
    (nf 2 1 4 (by decide)) (nf 2 1 0 (by decide)) (nf 2 3 4 (by decide))
    (nf 1 3 0 (by decide)) (nf 0 3 4 (by decide)) no3 no4

/-- C6 : un code de complexe Δ(C6) sans le mot 1 ni le mot 2 n'est pas fermé convexe. -/
theorem C6_exclusion (V : Fin 5 → Set E) (hc : ∀ i, IsClosed (V i)) (hconv : ∀ i, Convex ℝ (V i))
    (C : Set (Finset (Fin 5))) (hreal : Realizes V C)
    (hΔ : ∀ c ∈ C, ∃ F ∈ facets6, c ⊆ F) (hfac : ∀ F ∈ facets6, F ∈ C)
    (no1 : ({0} : Finset (Fin 5)) ∉ C) (no2 : ({1} : Finset (Fin 5)) ∉ C) : False := by
  have nf : ∀ (a b c : Fin 5), (∀ F ∈ facets6, ¬ ({a, b, c} : Finset (Fin 5)) ⊆ F) →
      ∀ d ∈ C, a ∈ d → b ∈ d → c ∈ d → False := by
    intro a b c h d hd ha hb hcc
    obtain ⟨F, hF, hdF⟩ := hΔ d hd
    exact h F hF (fun i hi => hdF (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption))
  -- rôles : U = 1, W = 3, M = 4, N = 2, R = 5
  refine code_exclusion V hc hconv C hreal 0 2 3 1 4 (by decide)
    ⟨{0, 1, 2}, hfac _ (by decide), by decide, by decide⟩
    ⟨{0, 3, 4}, hfac _ (by decide), by decide, by decide, by decide⟩
    ⟨{1, 2, 3}, hfac _ (by decide), by decide, by decide, by decide⟩
    (nf 0 2 3 (by decide)) (nf 0 2 4 (by decide)) (nf 0 1 3 (by decide))
    (nf 2 1 4 (by decide)) (nf 4 1 3 (by decide)) no1 no2

/-- C15 : un code de complexe Δ(C15) auquel manquent deux singletons voisins k et k+1 (modulo 5)
n'est pas fermé convexe. -/
theorem C15_exclusion (V : Fin 5 → Set E) (hc : ∀ i, IsClosed (V i)) (hconv : ∀ i, Convex ℝ (V i))
    (C : Set (Finset (Fin 5))) (hreal : Realizes V C)
    (hΔ : ∀ c ∈ C, ∃ F ∈ facets15, c ⊆ F) (hfac : ∀ F ∈ facets15, F ∈ C)
    (k : Fin 5) (nok : ({k} : Finset (Fin 5)) ∉ C) (nok1 : ({k + 1} : Finset (Fin 5)) ∉ C) : False := by
  have nf : ∀ (a b c : Fin 5), (∀ F ∈ facets15, ¬ ({a, b, c} : Finset (Fin 5)) ⊆ F) →
      ∀ d ∈ C, a ∈ d → b ∈ d → c ∈ d → False := by
    intro a b c h d hd ha hb hcc
    obtain ⟨F, hF, hdF⟩ := hΔ d hd
    exact h F hF (fun i hi => hdF (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption))
  -- pour k = 4 (indice 3) : U = 4, W = 1, M = 2, N = 5, R = 3 ; les autres cas par rotation
  refine code_exclusion V hc hconv C hreal k (k + 2) (k + 3) (k + 1) (k + 4)
    (by clear nok nok1; revert k; decide)
    ⟨{k, k + 1, k + 2}, hfac _ (by clear nok nok1; revert k; decide), by simp, by simp⟩
    ⟨{k + 3, k + 4, k}, hfac _ (by clear nok nok1; revert k; decide), by simp, by simp, by simp⟩
    ⟨{k + 1, k + 2, k + 3}, hfac _ (by clear nok nok1; revert k; decide), by simp, by simp, by simp⟩
    (nf k (k + 2) (k + 3) (by clear nok nok1; revert k; decide)) (nf k (k + 2) (k + 4) (by clear nok nok1; revert k; decide))
    (nf k (k + 1) (k + 3) (by clear nok nok1; revert k; decide)) (nf (k + 2) (k + 1) (k + 4) (by clear nok nok1; revert k; decide))
    (nf (k + 4) (k + 1) (k + 3) (by clear nok nok1; revert k; decide)) nok nok1

/-- Les singletons d'un ensemble S ne contiennent aucun triplet {i, i+1, i+3}
si et seulement si deux neurones voisins manquent. -/
theorem triplet_iff_voisins : ∀ S : Finset (Fin 5),
    (∀ i : Fin 5, ¬ ({i, i + 1, i + 3} : Finset (Fin 5)) ⊆ S) ↔ ∃ k : Fin 5, k ∉ S ∧ k + 1 ∉ S := by
  decide
