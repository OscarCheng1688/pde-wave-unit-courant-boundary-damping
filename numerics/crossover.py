"""Crossover Courant number lam -> 1: rates for lam = 1 - beta h^2 and lam = 1 - h (k = 0.5).
Exploratory numerics only."""
import sys, numpy as np
sys.path.insert(0, sys.argv[1]); from decay_rates import step_matrix
k=0.5
for beta in [0.0, 1.0, 10.0]:
    for N in [20,40,80,160]:
        h=1/N; lam=1-beta*h*h
        A,dt=step_matrix(N,lam,k); r=max(abs(np.linalg.eigvals(A)))
        print(f"beta={beta:5.1f} N={N:4d} lam={lam:.6f} rate={-np.log(r)/dt:.6f}")
for c in [1.0]:
    for N in [20,40,80,160]:
        h=1/N; lam=1-c*h
        A,dt=step_matrix(N,lam,k); r=max(abs(np.linalg.eigvals(A)))
        print(f"1-lam=h  N={N:4d} rate={-np.log(r)/dt:.6f}  pred pi^2h^2/(4k(1-lam^2))={np.pi**2*h*h/(4*k*(1-lam**2)):.6f}")
