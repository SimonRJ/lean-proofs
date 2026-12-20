import json, sys
def lit(S):
    return '[' + ',\n  '.join('[' + ', '.join('[' + ','.join(map(str, l)) + ']' for l in s) + ']' for s in S) + ']'
def emit(m, n):
    S = json.load(open(f'certificates/cert_m{m}_n{n}.json'))
    return (f"/-- Dihedral single-cell string certificate, modulus {m}, n = {n}. -/\n"
            f"def cert_{m}_{n} : List (List (List ℕ)) :=\n  {lit(S)}\n\n"
            f"theorem cover_{m}_{n} : checkCover {n} cert_{m}_{n} = true := by decide +kernel\n"
            f"theorem chains_{m}_{n} : checkChains {m} {n} cert_{m}_{n} = true := by decide +kernel\n"
            f"theorem conj_{m}_{n} : checkConj cert_{m}_{n} = true := by decide +kernel\n\n"
            f"theorem stringCert_{m}_{n} : IsStringCert {m} {n} cert_{m}_{n} :=\n"
            f"  isStringCert_of_checks cover_{m}_{n} chains_{m}_{n} conj_{m}_{n}\n")
if __name__ == '__main__':
    print(emit(int(sys.argv[1]), int(sys.argv[2])))
