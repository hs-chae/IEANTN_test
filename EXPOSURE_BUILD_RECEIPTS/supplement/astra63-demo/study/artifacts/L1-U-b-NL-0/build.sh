#!/bin/bash
export LEAN_PATH=/work:$LEAN_PATH
lean -j2 Gain.lean
