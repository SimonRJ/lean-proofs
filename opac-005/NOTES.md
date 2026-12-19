# OPAC-005 derived formulas (numerically verified, de novo)

Coordinates: x=(x0..x4), sum x=1, Q=sum x_i^2 - sum x_i x_{i+1} (cyclic),
cc = x1+2x2+3x3+4x4, L = 1+x1+2x2+3x3-x4 (so L+5x4=cc+1).
Charges s(x) = (x0+x4, -x0+x1+x4, -x1+x2, -x2+x3-x4, -x3-x4), sum s=0.
Core size = 5Q-1. eps_r=(-1)^(s_r+r), k=#neg eps in {0,2,4}, bgcore C=k/2-1.
W_x(u,q)=u^C Theta_+^(5-k) Theta_-^k, Theta_+=sum_a u^a q^(2a^2-a),
Theta_-=sum_a u^a q^(2a^2+a), D=prod(1-q^(2d)).
Psi = sum_x z^cc(x) q^Q(x) W_x / D^10.
Rotation rho_left(x)=(x1,x2,x3,x4,x0): Q,k invariant, L(rho x)=cc(x).
S_all=sum_x P_{x4}(z) z^L(x) q^Q W_x/D^2, P_t=(1-z^(5t))/(1-z^5).
(1-z^5)S_all=(1-z) * sum_x z^cc q^Q W_x/D^2, hence [5]S_all = that sum.
Involution iota(x)=(x0,x1+t,x2+t,x3,-t), t=x4: Q(iota)=Q+t, L(iota)=L+5t,
eps1,eps3 flip, others fixed; t odd => eps1=eps3; t even => W unchanged.
Pair (t>0): P_t z^L q^Q (W_x - q^t W_iota)/D^2.
Kernel odd t: (Theta_+^2 - q^t u Theta_-^2)/D^2 >=0 and symmetric
(u Theta_-^2 - q^t Theta_+^2)/D^2 >=0.
Proof: coeff u^j: q^(j^2-j) F_{t,j mod 2}, F=A_p-q^t A_{1-p},
A_p=sum_{d=p mod2} q^(d^2). F_1=sum_{d>=0,d=p mod2} q^(d^2)(1-q^(2d+2))^2,
F_t=F_1+q(1-q^(t-1))A_{1-p}. Divide D^2: coloured-pair restrictions.
Even t pair: (1-q^t)W/D^2>=0. H=D^(-8) S_paired, [5]H=Psi.
Beta sets: B={rowLen i-i-1}, size/bg/cc additive functionals
phi_size=b+1, phi_bg=(b odd ? -1:0), phi_cc=h(b mod5), h=(0,1,1,0,-2),
cc=1+F_h(B). Runner decomposition t=5 (quotient mu_r, bg=C+sum eps_r bg mu_r)
and t=2 (mu: |mu|=2a^2-a+2(|nu0|+|nu1|), bg mu=a).
