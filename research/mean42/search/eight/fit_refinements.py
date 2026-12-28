"""Optional reconstruction of the three additional unconditional books."""
from discover import solve
from refine import RATES

for unit,params in RATES.items():
    solve(name=f'refine-{unit}.json',unit=unit,fees=params[1:5],limit=params[5])
