"""Variant PAIRS+: add one rule so that the final configuration is terminal for ALL robots,
crashed ones included (Definition 2 of [Ooshita2022Ring] read literally)."""
import sys
import sim
sim.RULES[(('W',), 'G', ('G',), ('G', 'W'))] = ('G', -1)   # R4: blocked leader steps back onto its W side
sim.main()
