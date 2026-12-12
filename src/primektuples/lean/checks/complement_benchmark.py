"""Evaluate the continuous comparison integrals from COMPLEMENT.md."""
from math import factorial, pi
import csv
import sys

import numpy as np


def benchmark(k, order=96):
    """I_k by Gauss-Legendre quadrature after integration by parts."""
    if k < 2:
        raise ValueError('require k >= 2')
    if k % 2:
        return 0.
    nodes, weights = np.polynomial.legendre.leggauss(order)
    theta = pi*(1+nodes)/2
    integral = np.dot(weights, theta**(k-1)/np.tan(theta/2))
    return (-1)**(1+k//2)*integral/(2*factorial(k-1))


if __name__ == '__main__':
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['distinct', 'coefficient', 'partial_sum'])
    total = 0.
    for k in range(2, 22, 2):
        value = benchmark(k)
        total += value
        writer.writerow([k, f'{value:.12f}', f'{total:.12f}'])
