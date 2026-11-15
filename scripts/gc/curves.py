"""Concrete curves, fibres and divisors for the G3 prototype (places chosen by hand)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rr import *  # noqa

th = z_


def setup(name):
    if name == "E1":   # y^2 = x^3 + x + 1, genus 1
        C = MC.Curve(sp.sympify("y**2 - x**3 - x - 1"), name)
        fins = {
            "x": [Place(C, th, 0, 1, 1, 0, 1, name="E(0,1)"), Place(C, th, 0, 1, 1, 0, -1, name="E(0,-1)")],
        }
        inf = [Place(C, th, 0, 2, 1, -3, 1, infinite=True, name="Einf")]
        g = 1
    elif name == "H2":  # y^2 = x^5 - x + 1, genus 2 (hyperelliptic)
        C = MC.Curve(sp.sympify("y**2 - x**5 + x - 1"), name)
        fins = {
            "x": [Place(C, th, 0, 1, 1, 0, 1, name="H(0,1)"), Place(C, th, 0, 1, 1, 0, -1, name="H(0,-1)")],
            "x - 1": [Place(C, th, 1, 1, 1, 0, 1, name="H(1,1)"), Place(C, th, 1, 1, 1, 0, -1, name="H(1,-1)")],
            "x**5 - x + 1": [Place(C, th**5 - th + 1, th, 2, 1 / (5 * th**4 - 1), 1, 1, name="Hw")],
        }
        inf = [Place(C, th, 0, 2, 1, -5, 1, infinite=True, name="Hinf")]
        g = 2
    elif name == "P3":  # y^3 = x^4 + 1, genus 3, a smooth plane quartic (non-hyperelliptic)
        C = MC.Curve(sp.sympify("y**3 - x**4 - 1"), name)
        fins = {
            "x": [Place(C, th, 0, 1, 1, 0, 1, name="P(0,1)"), Place(C, th**2 + th + 1, 0, 1, 1, 0, th, name="P(0,w)")],
            "x - 2": [Place(C, th**3 - 17, 2, 1, 1, 0, th, name="P(2,17^1/3)")],
            "x**4 + 1": [Place(C, th**4 + 1, th, 3, -th / 4, 1, 1, name="Pram")],
        }
        inf = [Place(C, th, 0, 3, 1, -4, 1, infinite=True, name="Pinf")]
        g = 3
    elif name == "S1":  # y^2 = x^2 (x^3 + x + 1): singular at x = 0, integral basis {1, y/x}; genus 1
        C = MC.Curve(sp.sympify("y**2 - x**5 - x**3 - x**2"), name)
        fins = {
            "x": [Place(C, th, 0, 1, 1, 1, 1, name="S(0,+)"), Place(C, th, 0, 1, 1, 1, -1, name="S(0,-)")],
            "x - 1": [Place(C, th**2 - 3, 1, 1, 1, 0, th, name="S(1,sqrt3)")],
        }
        inf = [Place(C, th, 0, 2, 1, -5, 1, infinite=True, name="Sinf")]
        g = 1
    else:
        raise KeyError(name)
    B, _, _ = MC.integral_basis(C)
    fibres = {k: Fibre(Apoly(sp.sympify(k)), v) for k, v in fins.items()}
    return C, B, fibres, Fibre(None, inf), g
