"""Compatibility entry point of the original prototype:  python main.py ONTOLOGY SIGNATURE

Equivalent to  python -m gemo ONTOLOGY SIGNATURE  (writes gmStar.owl in the current directory).
"""
import sys

from gemo.cli import main

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
