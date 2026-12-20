# Leftover regions as crystal-string tails (RESEARCH.md §26)

- `tails2.py`: for each Durfee size, groups the corner states of each remainder pattern into
  sl₂ crystal strings (signature rule in `starOrd` order) and checks whether the Glaisher step
  keeps each string tail whole (`whole`), removes it whole (`killed`) or cuts it (`partial`).
- `surplus.py m d`: tail counts by type ℓ = L mod m in each same-size group, the most same-size
  cycles, and how many complementary tail pairs (ℓ with m − ℓ) there are.
- `samers.py m d`: how many complementary pairs can be made inside one remainder pattern.
- `tails.py`, `tails4.py`: first versions of the same counts.
