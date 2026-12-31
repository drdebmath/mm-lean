"""Print the 3x3-box initial shapes (33 classes, as in search.init_shapes) in tsearch input format."""
from search import init_shapes
for sh in init_shapes(3):
    print(' '.join('%d %d %d' % t for t in sh))
