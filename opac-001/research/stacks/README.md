# Stack lengths and tableau Durfee symbols (RESEARCH.md §30)

- `tsym.py m n`: lists the tableau Durfee symbols of n (Durfee symbols whose two rows, written
  increasing, form a semistandard tableau) by complementary rank classes.
- `tab.py`: checks that these are exactly the highest-weight Durfee data (increasing tensor
  order), i.e. that hw data of Durfee size d and rank r ↔ two-row SSYT of shape (b + r, b) with
  entries ≤ d and entry sum n − d².
- `hw.py m n rev types…`: the same through the crystal signature rule (either tensor order).
- `classcheck.py`: n_ℓ = n_{m−ℓ} for the tableau symbols (mod 5 up to 44, mod 7 up to 40).
- `carries.py m NMAX DMAX`: the per-Durfee imbalances D_d = n_ℓ − n_{m−ℓ} (construction
  independent) and their partial sums.
- `refine.py`: tests whether simple statistics refine the balance (none do).
