import Conjectures.SierksmaTverberg.PlanarThirteenFiveParts.Core

namespace SierksmaThirteen

private abbrev L := @BitTrie.leaf Nat
private abbrev N := @BitTrie.node Nat

def ways3Tree : BitTrie Nat :=
  N (N (L 0) (N (L 1) (L 0))) (N (N (L 0) (L 1)) (L 0))

def ways6Tree : BitTrie Nat :=
  N (N (N (L 0) (N (N (L 0) (N (L 2) (L 0))) (N (N (L 4) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 2) (L 0))) (N (L 2) (N (L 2) (L 0)))) (N (N (N (L 0) (L 4)) (N (L 2) (L 0))) (L 0)))) (N (N (N (L 0) (N (N (L 0) (L 2)) (N (L 4) (L 0)))) (N (N (N (L 0) (L 2)) (L 2)) (N (N (L 0) (L 2)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 4))) (N (N (L 0) (L 2)) (L 0))) (L 0)))

def ways9Tree : BitTrie Nat :=
  N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L 6) (L 0))) (N (N (L 12) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 12) (L 0))) (N (N (L 24) (L 0)) (L 0))) (N (N (N (L 36) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L 8) (L 0))) (N (N (L 16) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 12) (L 0))) (N (N (L 20) (L 6)) (N (L 8) (L 0)))) (N (N (N (L 24) (L 12)) (N (L 12) (L 0))) (N (N (L 12) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L 12) (L 0))) (N (N (L 16) (L 12)) (N (L 16) (L 0)))) (N (N (N (L 12) (L 24)) (N (L 20) (L 0))) (N (N (L 16) (L 0)) (L 0)))) (N (N (N (N (L 0) (L 36)) (N (L 24) (L 0))) (N (N (L 12) (L 0)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L 6) (L 0))) (N (N (L 12) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 8) (L 0))) (N (N (L 12) (L 8)) (N (L 12) (L 0)))) (N (N (N (L 12) (L 16)) (N (L 20) (L 0))) (N (N (L 24) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L 6) (L 0))) (N (N (L 8) (L 12)) (N (L 20) (L 0)))) (N (N (N (L 6) (L 20)) (N (L 22) (L 6))) (N (N (L 20) (L 8)) (N (L 6) (L 0))))) (N (N (N (N (L 0) (L 24)) (N (L 20) (L 12))) (N (L 12) (N (L 8) (L 0)))) (N (N (N (L 0) (L 12)) (N (L 6) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (L 12)) (N (L 24) (L 0)))) (N (N (N (L 0) (L 16)) (N (L 20) (L 12))) (N (L 16) (N (L 12) (L 0))))) (N (N (N (N (L 0) (L 12)) (N (L 12) (L 24))) (N (N (L 8) (L 20)) (N (L 12) (L 0)))) (N (N (N (L 0) (L 16)) (N (L 8) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (L 36))) (N (N (L 0) (L 24)) (N (L 12) (L 0)))) (N (N (N (L 0) (L 12)) (N (L 6) (L 0))) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L 6)) (N (L 12) (L 0)))) (N (N (N (L 0) (L 12)) (N (L 24) (L 0))) (N (N (L 36) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (L 8)) (N (L 16) (L 0)))) (N (N (N (L 0) (L 12)) (N (L 20) (L 8))) (N (N (L 24) (L 12)) (N (L 12) (L 0))))) (N (N (N (N (L 0) (L 12)) (L 16)) (N (N (L 12) (L 20)) (N (L 16) (L 0)))) (N (N (N (L 0) (L 24)) (N (L 12) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (L 6)) (N (L 12) (L 0)))) (N (N (N (L 0) (L 8)) (L 12)) (N (N (L 12) (L 20)) (N (L 24) (L 0))))) (N (N (N (N (L 0) (L 6)) (N (L 8) (L 20))) (N (N (L 6) (L 22)) (N (L 20) (L 6)))) (N (N (N (L 0) (L 20)) (N (L 12) (L 8))) (N (N (L 0) (L 6)) (L 0))))) (N (N (N (N (L 0) (N (L 0) (L 24))) (N (N (L 0) (L 20)) (N (L 16) (L 12)))) (N (N (N (L 0) (L 12)) (N (L 8) (L 12))) (N (N (L 0) (L 8)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 12))) (N (N (L 0) (L 6)) (L 0))) (L 0))))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L 12))) (N (N (L 0) (L 24)) (N (L 36) (L 0))))) (N (N (N (L 0) (N (L 0) (L 16))) (N (N (L 0) (L 20)) (N (L 24) (L 12)))) (N (N (N (L 0) (L 16)) (N (L 12) (L 16))) (N (N (L 0) (L 12)) (L 0))))) (N (N (N (N (L 0) (N (L 0) (L 12))) (N (N (L 0) (L 12)) (N (L 12) (L 24)))) (N (N (N (L 0) (L 8)) (N (L 6) (L 20))) (N (N (L 0) (L 12)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 16))) (N (N (L 0) (L 8)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (N (L 0) (L 36)))) (N (N (L 0) (N (L 0) (L 24))) (N (N (L 0) (L 12)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 12))) (N (N (L 0) (L 6)) (L 0))) (L 0))) (L 0))))

def ways12Tree : BitTrie Nat :=
  N (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L 24) (L 0))) (N (N (L 48) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 48) (L 0))) (N (N (L 96) (L 0)) (L 0))) (N (N (N (L 144) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L 48) (L 0))) (N (N (L 96) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 96) (L 0))) (N (N (L 192) (L 0)) (L 0))) (N (N (N (L 288) (L 0)) (L 0)) (L 0)))) (N (N (N (N (L 0) (N (L 144) (L 0))) (N (N (L 288) (L 0)) (L 0))) (N (N (N (L 432) (L 0)) (L 0)) (L 0))) (N (N (N (N (L 576) (L 0)) (L 0)) (L 0)) (L 0)))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L 36) (L 0))) (N (N (L 72) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 72) (L 0))) (N (N (L 144) (L 0)) (L 0))) (N (N (N (L 216) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L 60) (L 0))) (N (N (L 120) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 108) (L 0))) (N (N (L 204) (L 24)) (N (L 36) (L 0)))) (N (N (N (L 288) (L 48)) (N (L 60) (L 0))) (N (N (L 72) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L 144) (L 0))) (N (N (L 264) (L 48)) (N (L 72) (L 0)))) (N (N (N (L 360) (L 96)) (N (L 108) (L 0))) (N (N (L 120) (L 0)) (L 0)))) (N (N (N (N (L 432) (L 144)) (N (L 144) (L 0))) (N (N (L 144) (L 0)) (L 0))) (N (N (N (L 144) (L 0)) (L 0)) (L 0)))))) (N (N (N (N (L 0) (N (N (L 0) (N (L 72) (L 0))) (N (N (L 144) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 120) (L 0))) (N (N (L 216) (L 48)) (N (L 72) (L 0)))) (N (N (N (L 288) (L 96)) (N (L 120) (L 0))) (N (N (L 144) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L 144) (L 0))) (N (N (L 240) (L 96)) (N (L 144) (L 0)))) (N (N (N (L 288) (L 192)) (N (L 204) (L 0))) (N (N (L 216) (L 0)) (L 0)))) (N (N (N (L 288) (N (L 264) (L 0))) (N (N (L 240) (L 0)) (L 0))) (N (N (N (L 216) (L 0)) (L 0)) (L 0))))) (N (N (N (N (N (L 0) (N (L 144) (L 0))) (N (N (L 216) (L 144)) (N (L 216) (L 0)))) (N (N (N (L 216) (L 288)) (N (L 288) (L 0))) (N (N (L 288) (L 0)) (L 0)))) (N (N (N (N (L 144) (L 432)) (N (L 360) (L 0))) (N (N (L 288) (L 0)) (L 0))) (N (N (N (L 216) (L 0)) (L 0)) (L 0)))) (N (N (N (N (N (L 0) (L 576)) (N (L 432) (L 0))) (N (N (L 288) (L 0)) (L 0))) (N (N (N (L 144) (L 0)) (L 0)) (L 0))) (L 0)))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L 36) (L 0))) (N (N (L 72) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 72) (L 0))) (N (N (L 144) (L 0)) (L 0))) (N (N (N (L 216) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L 56) (L 0))) (N (N (L 112) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 96) (L 0))) (N (N (L 176) (L 36)) (N (L 56) (L 0)))) (N (N (N (L 240) (L 72)) (N (L 96) (L 0))) (N (N (L 120) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L 120) (L 0))) (N (N (L 208) (L 72)) (N (L 112) (L 0)))) (N (N (N (L 264) (L 144)) (N (L 176) (L 0))) (N (N (L 208) (L 0)) (L 0)))) (N (N (N (N (L 288) (L 216)) (N (L 240) (L 0))) (N (N (L 264) (L 0)) (L 0))) (N (N (N (L 288) (L 0)) (L 0)) (L 0)))))) (N (N (N (N (L 0) (N (N (L 0) (N (L 60) (L 0))) (N (N (L 120) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 96) (L 0))) (N (N (L 168) (L 60)) (N (L 96) (L 0)))) (N (N (N (L 216) (L 120)) (N (L 168) (L 0))) (N (N (L 216) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L 108) (L 0))) (N (N (L 176) (L 108)) (N (L 176) (L 0)))) (N (N (L 204) (N (L 248) (L 24))) (N (N (L 280) (L 36)) (N (L 36) (L 0))))) (N (N (N (N (L 192) (L 288)) (N (L 304) (L 48))) (N (N (L 304) (L 60)) (N (L 56) (L 0)))) (N (N (N (L 288) (L 72)) (N (L 60) (L 0))) (N (N (L 48) (L 0)) (L 0)))))) (N (N (N (N (N (L 0) (N (L 96) (L 0))) (N (L 144) (N (L 240) (L 0)))) (N (N (N (L 144) (L 264)) (N (L 304) (L 48))) (N (N (L 320) (L 72)) (N (L 72) (L 0))))) (N (N (N (N (L 96) (L 360)) (N (L 344) (L 96))) (N (N (L 304) (L 108)) (N (L 96) (L 0)))) (N (N (N (L 240) (L 120)) (N (L 96) (L 0))) (N (N (L 72) (L 0)) (L 0))))) (N (N (N (N (N (L 0) (L 432)) (N (L 360) (L 144))) (N (N (L 264) (L 144)) (N (L 120) (L 0)))) (N (N (L 144) (N (L 108) (L 0))) (N (N (L 72) (L 0)) (L 0)))) (N (N (N (N (L 0) (L 144)) (N (L 96) (L 0))) (N (N (L 48) (L 0)) (L 0))) (L 0)))))) (N (N (N (N (N (L 0) (N (N (L 0) (N (L 48) (L 0))) (N (N (L 96) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 72) (L 0))) (N (N (L 120) (L 72)) (N (L 120) (L 0)))) (N (N (L 144) (N (L 216) (L 0))) (N (N (L 288) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L 72) (L 0))) (N (N (L 112) (L 120)) (N (L 208) (L 0)))) (N (N (N (L 120) (L 216)) (N (L 280) (L 48))) (N (N (L 320) (L 72)) (N (L 72) (L 0))))) (N (N (N (N (L 96) (L 288)) (N (L 320) (L 96))) (N (N (L 320) (L 120)) (N (L 112) (L 0)))) (N (N (N (L 288) (L 144)) (N (L 120) (L 0))) (N (N (L 96) (L 0)) (L 0)))))) (N (N (N (N (N (L 0) (N (L 48) (L 0))) (N (N (L 72) (L 144)) (N (L 264) (L 0)))) (N (N (N (L 72) (L 240)) (N (L 304) (L 96))) (N (N (L 320) (L 144)) (N (L 144) (L 0))))) (N (N (N (N (L 48) (L 288)) (N (L 304) (L 192))) (N (N (L 280) (L 204)) (N (L 176) (L 0)))) (N (N (L 216) (N (L 168) (L 0))) (N (N (L 120) (L 0)) (L 0))))) (N (N (N (N (N (L 0) (L 288)) (N (L 264) (L 288))) (N (N (L 208) (L 264)) (N (L 208) (L 0)))) (N (N (N (L 120) (L 240)) (N (L 176) (L 0))) (N (N (L 112) (L 0)) (L 0)))) (N (N (N (N (L 0) (L 216)) (N (L 144) (L 0))) (N (N (L 72) (L 0)) (L 0))) (L 0))))) (N (N (N (N (N (L 0) (N (N (L 0) (L 144)) (N (L 288) (L 0)))) (N (N (N (L 0) (L 216)) (N (L 288) (L 144))) (N (N (L 288) (L 216)) (N (L 216) (L 0))))) (N (N (N (N (L 0) (L 216)) (N (L 240) (L 288))) (N (N (L 216) (L 288)) (N (L 240) (L 0)))) (N (N (N (L 144) (L 288)) (N (L 216) (L 0))) (N (N (L 144) (L 0)) (L 0))))) (N (N (N (N (N (L 0) (L 144)) (N (L 144) (L 432))) (N (N (L 120) (L 360)) (N (L 264) (L 0)))) (N (N (N (L 72) (L 288)) (N (L 204) (L 0))) (N (N (L 120) (L 0)) (L 0)))) (N (N (N (N (L 0) (L 216)) (N (L 144) (L 0))) (N (N (L 72) (L 0)) (L 0))) (L 0)))) (N (N (N (N (N (L 0) (N (L 0) (L 576))) (N (N (L 0) (L 432)) (N (L 288) (L 0)))) (N (N (N (L 0) (L 288)) (N (L 192) (L 0))) (N (N (L 96) (L 0)) (L 0)))) (N (N (N (N (L 0) (L 144)) (N (L 96) (L 0))) (N (N (L 48) (L 0)) (L 0))) (L 0))) (L 0)))))) (N (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L 24) (L 0))) (N (N (L 48) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 48) (L 0))) (N (N (L 96) (L 0)) (L 0))) (N (N (N (L 144) (L 0)) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (N (L 36) (L 0))) (N (N (L 72) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 60) (L 0))) (N (N (L 108) (L 36)) (N (L 60) (L 0)))) (N (N (N (L 144) (L 72)) (N (L 108) (L 0))) (N (N (L 144) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L 72) (L 0))) (N (N (L 120) (L 72)) (N (L 120) (L 0)))) (N (N (L 144) (N (L 204) (L 0))) (N (N (L 264) (L 0)) (L 0)))) (N (N (N (N (L 144) (L 216)) (N (L 288) (L 0))) (N (N (L 360) (L 0)) (L 0))) (N (N (N (L 432) (L 0)) (L 0)) (L 0)))))) (N (N (N (N (L 0) (N (N (L 0) (N (L 36) (L 0))) (N (N (L 72) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 56) (L 0))) (N (N (L 96) (L 56)) (N (L 96) (L 0)))) (N (N (N (L 120) (L 112)) (N (L 176) (L 0))) (N (N (L 240) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L 60) (L 0))) (N (L 96) (N (L 168) (L 0)))) (N (N (N (L 108) (L 176)) (N (L 248) (L 36))) (N (N (L 304) (L 56)) (N (L 60) (L 0))))) (N (N (N (N (L 96) (L 240)) (N (L 304) (L 72))) (N (N (L 344) (L 96)) (N (L 96) (L 0)))) (N (N (N (L 360) (L 120)) (N (L 108) (L 0))) (N (N (L 96) (L 0)) (L 0)))))) (N (N (N (N (N (L 0) (N (L 48) (L 0))) (N (N (L 72) (L 120)) (N (L 216) (L 0)))) (N (N (N (L 72) (L 208)) (N (L 280) (L 72))) (N (N (L 320) (L 112)) (N (L 120) (L 0))))) (N (N (N (N (L 48) (L 264)) (N (L 304) (L 144))) (N (N (L 304) (L 176)) (N (L 168) (L 0)))) (N (N (N (L 264) (L 208)) (N (L 176) (L 0))) (N (N (L 144) (L 0)) (L 0))))) (N (N (N (N (N (L 0) (L 288)) (N (L 288) (L 216))) (N (L 240) (N (L 216) (L 0)))) (N (N (N (L 144) (L 264)) (N (L 204) (L 0))) (N (N (L 144) (L 0)) (L 0)))) (N (N (N (N (L 0) (L 288)) (N (L 192) (L 0))) (N (N (L 96) (L 0)) (L 0))) (L 0)))))) (N (N (N (N (N (L 0) (N (N (L 0) (N (L 24) (L 0))) (N (N (L 48) (L 0)) (L 0)))) (N (N (N (L 0) (N (L 36) (L 0))) (N (L 60) (N (L 108) (L 0)))) (N (N (N (L 72) (L 120)) (N (L 204) (L 0))) (N (N (L 288) (L 0)) (L 0))))) (N (N (N (N (L 0) (N (L 36) (L 0))) (N (N (L 56) (L 96)) (N (L 176) (L 0)))) (N (N (N (L 60) (L 168)) (N (L 248) (L 60))) (N (N (L 304) (L 96)) (N (L 108) (L 0))))) (N (N (N (N (L 48) (L 216)) (N (L 280) (L 120))) (N (N (L 304) (L 168)) (N (L 176) (L 0)))) (N (N (N (L 288) (L 216)) (N (L 204) (L 0))) (N (N (L 192) (L 0)) (L 0)))))) (N (N (N (N (N (L 0) (N (L 24) (L 0))) (N (N (L 36) (L 108)) (N (L 204) (L 0)))) (N (N (N (L 36) (L 176)) (N (L 248) (L 108))) (N (N (L 280) (L 176)) (N (L 204) (L 0))))) (N (N (N (N (L 24) (L 204)) (N (L 248) (L 204))) (N (L 248) (N (L 248) (L 24)))) (N (N (N (L 204) (L 280)) (N (L 248) (L 36))) (N (N (L 204) (L 36)) (N (L 24) (L 0)))))) (N (N (N (N (N (L 0) (L 192)) (N (L 204) (L 288))) (N (N (L 176) (L 304)) (N (L 280) (L 48)))) (N (N (N (L 108) (L 304)) (N (L 248) (L 60))) (N (N (L 176) (L 56)) (N (L 36) (L 0))))) (N (N (N (N (L 0) (L 288)) (N (L 204) (L 72))) (N (N (L 108) (L 60)) (N (L 36) (L 0)))) (N (N (N (L 0) (L 48)) (N (L 24) (L 0))) (L 0)))))) (N (N (N (N (N (L 0) (N (N (L 0) (L 96)) (N (L 192) (L 0)))) (N (N (N (L 0) (L 144)) (N (L 204) (L 144))) (N (N (L 216) (L 240)) (N (L 288) (L 0))))) (N (N (N (N (L 0) (L 144)) (N (L 176) (L 264))) (N (N (L 168) (L 304)) (N (L 304) (L 48)))) (N (N (N (L 120) (L 320)) (N (L 280) (L 72))) (N (N (L 216) (L 72)) (N (L 48) (L 0)))))) (N (N (N (N (N (L 0) (L 96)) (N (L 108) (L 360))) (N (N (L 96) (L 344)) (N (L 304) (L 96)))) (N (N (N (L 60) (L 304)) (N (L 248) (L 108))) (N (N (L 168) (L 96)) (N (L 60) (L 0))))) (N (N (N (N (L 0) (L 240)) (N (L 176) (L 120))) (N (L 96) (N (L 56) (L 0)))) (N (N (N (L 0) (L 72)) (N (L 36) (L 0))) (L 0))))) (N (N (N (N (N (L 0) (N (L 0) (L 432))) (N (N (L 0) (L 360)) (N (L 288) (L 144)))) (N (N (N (L 0) (L 264)) (N (L 204) (L 144))) (N (L 120) (N (L 72) (L 0))))) (N (N (N (N (L 0) (L 144)) (N (L 108) (L 144))) (N (N (L 60) (L 108)) (N (L 60) (L 0)))) (N (N (N (L 0) (L 72)) (N (L 36) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (L 144))) (N (N (L 0) (L 96)) (N (L 48) (L 0)))) (N (N (N (L 0) (L 48)) (N (L 24) (L 0))) (L 0))) (L 0)))))) (N (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L 48)) (N (L 96) (L 0)))) (N (N (N (L 0) (L 96)) (N (L 192) (L 0))) (N (N (L 288) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (L 72)) (N (L 144) (L 0)))) (N (N (N (L 0) (L 120)) (N (L 204) (L 72))) (N (N (L 264) (L 120)) (N (L 144) (L 0))))) (N (N (N (N (L 0) (L 144)) (N (L 216) (L 144))) (N (N (L 240) (L 216)) (N (L 240) (L 0)))) (N (N (N (L 216) (L 288)) (N (L 288) (L 0))) (N (N (L 288) (L 0)) (L 0)))))) (N (N (N (N (L 0) (N (N (L 0) (L 72)) (N (L 144) (L 0)))) (N (N (N (L 0) (L 112)) (N (L 176) (L 120))) (N (L 208) (N (L 264) (L 0))))) (N (N (N (N (L 0) (L 120)) (N (L 168) (L 216))) (N (N (L 176) (L 280)) (N (L 304) (L 48)))) (N (N (N (L 144) (L 320)) (N (L 304) (L 72))) (N (N (L 264) (L 72)) (N (L 48) (L 0)))))) (N (N (N (N (N (L 0) (L 96)) (N (L 120) (L 288))) (N (N (L 112) (L 320)) (N (L 320) (L 96)))) (N (N (N (L 72) (L 320)) (N (L 280) (L 120))) (N (N (L 208) (L 112)) (N (L 72) (L 0))))) (N (N (N (N (L 0) (L 288)) (N (L 216) (L 144))) (N (L 120) (N (L 72) (L 0)))) (N (N (N (L 0) (L 96)) (N (L 48) (L 0))) (L 0)))))) (N (N (N (N (N (L 0) (N (N (L 0) (L 48)) (N (L 96) (L 0)))) (N (N (N (L 0) (L 72)) (N (L 108) (L 144))) (N (N (L 120) (L 264)) (N (L 360) (L 0))))) (N (N (N (N (L 0) (L 72)) (N (L 96) (L 240))) (N (N (L 96) (L 304)) (N (L 344) (L 96)))) (N (N (N (L 72) (L 320)) (N (L 304) (L 144))) (N (N (L 240) (L 144)) (N (L 96) (L 0)))))) (N (N (N (N (N (L 0) (L 48)) (N (L 60) (L 288))) (N (N (L 56) (L 304)) (N (L 304) (L 192)))) (N (N (N (L 36) (L 280)) (N (L 248) (L 204))) (N (L 176) (N (L 108) (L 0))))) (N (N (N (N (L 0) (L 216)) (N (L 168) (L 216))) (N (N (L 96) (L 168)) (N (L 96) (L 0)))) (N (N (N (L 0) (L 120)) (N (L 60) (L 0))) (L 0))))) (N (N (N (N (N (L 0) (N (L 0) (L 288))) (N (N (L 0) (L 264)) (N (L 240) (L 288)))) (N (N (N (L 0) (L 208)) (N (L 176) (L 264))) (N (N (L 112) (L 208)) (N (L 120) (L 0))))) (N (N (N (N (L 0) (L 120)) (N (L 96) (L 240))) (N (N (L 56) (L 176)) (N (L 96) (L 0)))) (N (N (N (L 0) (L 112)) (N (L 56) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (L 216))) (N (N (L 0) (L 144)) (N (L 72) (L 0)))) (N (N (N (L 0) (L 72)) (N (L 36) (L 0))) (L 0))) (L 0))))) (N (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L 144))) (N (N (L 0) (L 288)) (N (L 432) (L 0))))) (N (N (N (L 0) (N (L 0) (L 216))) (N (N (L 0) (L 288)) (N (L 360) (L 144)))) (N (N (N (L 0) (L 288)) (N (L 288) (L 216))) (N (L 216) (N (L 144) (L 0)))))) (N (N (N (N (L 0) (N (L 0) (L 216))) (N (N (L 0) (L 240)) (N (L 264) (L 288)))) (N (N (N (L 0) (L 216)) (N (L 204) (L 288))) (N (N (L 144) (L 240)) (N (L 144) (L 0))))) (N (N (N (N (L 0) (L 144)) (N (L 120) (L 288))) (N (N (L 72) (L 216)) (N (L 120) (L 0)))) (N (N (N (L 0) (L 144)) (N (L 72) (L 0))) (L 0))))) (N (N (N (N (N (L 0) (N (L 0) (L 144))) (N (N (L 0) (L 144)) (N (L 144) (L 432)))) (N (N (N (L 0) (L 120)) (N (L 108) (L 360))) (N (N (L 72) (L 264)) (N (L 144) (L 0))))) (N (N (N (N (L 0) (L 72)) (N (L 60) (L 288))) (N (N (L 36) (L 204)) (N (L 108) (L 0)))) (N (N (N (L 0) (L 120)) (N (L 60) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (L 216))) (N (N (L 0) (L 144)) (N (L 72) (L 0)))) (N (N (N (L 0) (L 72)) (N (L 36) (L 0))) (L 0))) (L 0)))) (N (N (N (N (N (L 0) (N (L 0) (N (L 0) (L 576)))) (N (N (L 0) (N (L 0) (L 432))) (N (N (L 0) (L 288)) (N (L 144) (L 0))))) (N (N (N (L 0) (N (L 0) (L 288))) (N (N (L 0) (L 192)) (N (L 96) (L 0)))) (N (N (N (L 0) (L 96)) (N (L 48) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (L 144))) (N (N (L 0) (L 96)) (N (L 48) (L 0)))) (N (N (N (L 0) (L 48)) (N (L 24) (L 0))) (L 0))) (L 0))) (L 0)))))) (N (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (N (L 0) (L 24)) (N (L 48) (L 0)))) (N (N (N (L 0) (L 48)) (N (L 96) (L 0))) (N (N (L 144) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (L 48)) (N (L 96) (L 0)))) (N (N (N (L 0) (L 96)) (N (L 192) (L 0))) (N (N (L 288) (L 0)) (L 0)))) (N (N (N (N (L 0) (L 144)) (N (L 288) (L 0))) (N (N (L 432) (L 0)) (L 0))) (N (N (N (L 576) (L 0)) (L 0)) (L 0)))))) (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L 36)) (N (L 72) (L 0)))) (N (N (N (L 0) (L 72)) (N (L 144) (L 0))) (N (N (L 216) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (L 60)) (N (L 120) (L 0)))) (N (N (N (L 0) (L 108)) (N (L 204) (L 36))) (N (N (L 288) (L 60)) (N (L 72) (L 0))))) (N (N (N (N (L 0) (L 144)) (N (L 264) (L 72))) (N (N (L 360) (L 108)) (N (L 120) (L 0)))) (N (N (N (L 432) (L 144)) (N (L 144) (L 0))) (N (N (L 144) (L 0)) (L 0)))))) (N (N (N (N (L 0) (N (N (L 0) (L 72)) (N (L 144) (L 0)))) (N (N (N (L 0) (L 120)) (N (L 216) (L 72))) (N (N (L 288) (L 120)) (N (L 144) (L 0))))) (N (N (N (N (L 0) (L 144)) (N (L 240) (L 144))) (N (N (L 288) (L 204)) (N (L 216) (L 0)))) (N (N (N (L 288) (L 264)) (N (L 240) (L 0))) (N (N (L 216) (L 0)) (L 0))))) (N (N (N (N (N (L 0) (L 144)) (L 216)) (N (N (L 216) (L 288)) (N (L 288) (L 0)))) (N (N (N (L 144) (L 360)) (N (L 288) (L 0))) (N (N (L 216) (L 0)) (L 0)))) (N (N (N (N (L 0) (L 432)) (N (L 288) (L 0))) (N (N (L 144) (L 0)) (L 0))) (L 0)))))) (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L 36)) (N (L 72) (L 0)))) (N (N (N (L 0) (L 72)) (N (L 144) (L 0))) (N (N (L 216) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (L 56)) (N (L 112) (L 0)))) (N (N (N (L 0) (L 96)) (N (L 176) (L 56))) (N (N (L 240) (L 96)) (N (L 120) (L 0))))) (N (N (N (N (L 0) (L 120)) (N (L 208) (L 112))) (N (N (L 264) (L 176)) (N (L 208) (L 0)))) (N (N (N (L 288) (L 240)) (N (L 264) (L 0))) (N (N (L 288) (L 0)) (L 0)))))) (N (N (N (N (L 0) (N (N (L 0) (L 60)) (N (L 120) (L 0)))) (N (N (N (L 0) (L 96)) (N (L 168) (L 96))) (N (N (L 216) (L 168)) (N (L 216) (L 0))))) (N (N (N (N (L 0) (L 108)) (L 176)) (N (N (L 204) (L 248)) (N (L 280) (L 36)))) (N (N (N (L 192) (L 304)) (N (L 304) (L 56))) (N (N (L 288) (L 60)) (N (L 48) (L 0)))))) (N (N (N (N (N (L 0) (L 96)) (N (L 144) (L 240))) (N (N (L 144) (L 304)) (N (L 320) (L 72)))) (N (N (N (L 96) (L 344)) (N (L 304) (L 96))) (N (N (L 240) (L 96)) (N (L 72) (L 0))))) (N (N (N (N (L 0) (L 360)) (N (L 264) (L 120))) (N (N (L 144) (L 108)) (N (L 72) (L 0)))) (N (N (N (L 0) (L 96)) (N (L 48) (L 0))) (L 0)))))) (N (N (N (N (N (L 0) (N (N (L 0) (L 48)) (N (L 96) (L 0)))) (N (N (N (L 0) (L 72)) (L 120)) (N (N (L 144) (L 216)) (N (L 288) (L 0))))) (N (N (N (N (L 0) (L 72)) (N (L 112) (L 208))) (N (N (L 120) (L 280)) (N (L 320) (L 72)))) (N (N (N (L 96) (L 320)) (N (L 320) (L 112))) (N (N (L 288) (L 120)) (N (L 96) (L 0)))))) (N (N (N (N (N (L 0) (L 48)) (N (L 72) (L 264))) (N (N (L 72) (L 304)) (N (L 320) (L 144)))) (N (N (N (L 48) (L 304)) (N (L 280) (L 176))) (N (N (L 216) (L 168)) (N (L 120) (L 0))))) (N (N (N (N (L 0) (L 264)) (L 208)) (N (N (L 120) (L 176)) (N (L 112) (L 0)))) (N (N (N (L 0) (L 144)) (N (L 72) (L 0))) (L 0))))) (N (N (N (N (N (L 0) (N (L 0) (L 288))) (N (N (L 0) (L 288)) (N (L 288) (L 216)))) (N (N (N (L 0) (L 240)) (N (L 216) (L 240))) (N (N (L 144) (L 216)) (N (L 144) (L 0))))) (N (N (N (N (L 0) (L 144)) (N (L 120) (L 264))) (N (N (L 72) (L 204)) (N (L 120) (L 0)))) (N (N (N (L 0) (L 144)) (N (L 72) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (L 288))) (N (N (L 0) (L 192)) (N (L 96) (L 0)))) (N (N (N (L 0) (L 96)) (N (L 48) (L 0))) (L 0))) (L 0)))))) (N (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (L 24)) (N (L 48) (L 0)))) (N (N (N (L 0) (L 48)) (N (L 96) (L 0))) (N (N (L 144) (L 0)) (L 0))))) (N (N (N (L 0) (N (N (L 0) (L 36)) (N (L 72) (L 0)))) (N (N (N (L 0) (L 60)) (N (L 108) (L 60))) (N (N (L 144) (L 108)) (N (L 144) (L 0))))) (N (N (N (N (L 0) (L 72)) (L 120)) (N (N (L 144) (L 204)) (N (L 264) (L 0)))) (N (N (N (L 144) (L 288)) (N (L 360) (L 0))) (N (N (L 432) (L 0)) (L 0)))))) (N (N (N (N (L 0) (N (N (L 0) (L 36)) (N (L 72) (L 0)))) (N (N (N (L 0) (L 56)) (L 96)) (N (N (L 120) (L 176)) (N (L 240) (L 0))))) (N (N (N (N (L 0) (L 60)) (N (L 96) (L 168))) (N (N (L 108) (L 248)) (N (L 304) (L 60)))) (N (N (N (L 96) (L 304)) (N (L 344) (L 96))) (N (N (L 360) (L 108)) (N (L 96) (L 0)))))) (N (N (N (N (N (L 0) (L 48)) (N (L 72) (L 216))) (N (N (L 72) (L 280)) (N (L 320) (L 120)))) (N (N (N (L 48) (L 304)) (N (L 304) (L 168))) (N (N (L 264) (L 176)) (N (L 144) (L 0))))) (N (N (N (N (L 0) (L 288)) (N (L 240) (L 216))) (N (N (L 144) (L 204)) (N (L 144) (L 0)))) (N (N (N (L 0) (L 192)) (N (L 96) (L 0))) (L 0)))))) (N (N (N (N (N (L 0) (N (N (L 0) (L 24)) (N (L 48) (L 0)))) (N (N (N (L 0) (L 36)) (N (L 60) (L 108))) (N (N (L 72) (L 204)) (N (L 288) (L 0))))) (N (N (N (N (L 0) (L 36)) (N (L 56) (L 176))) (N (N (L 60) (L 248)) (N (L 304) (L 108)))) (N (N (N (L 48) (L 280)) (N (L 304) (L 176))) (N (N (L 288) (L 204)) (N (L 192) (L 0)))))) (N (N (N (N (N (L 0) (L 24)) (N (L 36) (L 204))) (N (N (L 36) (L 248)) (N (L 280) (L 204)))) (N (N (N (L 24) (L 248)) (L 248)) (N (N (L 204) (L 248)) (N (L 204) (L 24))))) (N (N (N (N (L 0) (L 204)) (N (L 176) (L 280))) (N (N (L 108) (L 248)) (N (L 176) (L 36)))) (N (N (N (L 0) (L 204)) (N (L 108) (L 36))) (N (N (L 0) (L 24)) (L 0)))))) (N (N (N (N (N (L 0) (N (L 0) (L 192))) (N (N (L 0) (L 204)) (N (L 216) (L 288)))) (N (N (N (L 0) (L 176)) (N (L 168) (L 304))) (N (N (L 120) (L 280)) (N (L 216) (L 48))))) (N (N (N (N (L 0) (L 108)) (N (L 96) (L 304))) (N (N (L 60) (L 248)) (N (L 168) (L 60)))) (N (N (N (L 0) (L 176)) (N (L 96) (L 56))) (N (N (L 0) (L 36)) (L 0))))) (N (N (N (N (L 0) (N (L 0) (L 288))) (N (N (L 0) (L 204)) (N (L 120) (L 72)))) (N (N (N (L 0) (L 108)) (L 60)) (N (N (L 0) (L 36)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 48))) (N (N (L 0) (L 24)) (L 0))) (L 0)))))) (N (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L 96))) (N (N (L 0) (L 192)) (N (L 288) (L 0))))) (N (N (N (L 0) (N (L 0) (L 144))) (N (N (L 0) (L 204)) (N (L 264) (L 144)))) (N (N (N (L 0) (L 216)) (L 240)) (N (N (L 216) (L 288)) (N (L 288) (L 0)))))) (N (N (N (N (L 0) (N (L 0) (L 144))) (N (N (L 0) (L 176)) (N (L 208) (L 264)))) (N (N (N (L 0) (L 168)) (N (L 176) (L 304))) (N (N (L 144) (L 304)) (N (L 264) (L 48))))) (N (N (N (N (L 0) (L 120)) (N (L 112) (L 320))) (N (N (L 72) (L 280)) (N (L 208) (L 72)))) (N (N (N (L 0) (L 216)) (N (L 120) (L 72))) (N (N (L 0) (L 48)) (L 0)))))) (N (N (N (N (N (L 0) (N (L 0) (L 96))) (N (N (L 0) (L 108)) (N (L 120) (L 360)))) (N (N (N (L 0) (L 96)) (N (L 96) (L 344))) (N (N (L 72) (L 304)) (N (L 240) (L 96))))) (N (N (N (N (L 0) (L 60)) (N (L 56) (L 304))) (N (N (L 36) (L 248)) (N (L 176) (L 108)))) (N (N (N (L 0) (L 168)) (L 96)) (N (N (L 0) (L 60)) (L 0))))) (N (N (N (N (L 0) (N (L 0) (L 240))) (N (N (L 0) (L 176)) (N (L 112) (L 120)))) (N (N (N (L 0) (L 96)) (N (L 56) (L 96))) (N (N (L 0) (L 56)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 72))) (N (N (L 0) (L 36)) (L 0))) (L 0))))) (N (N (N (N (N (L 0) (N (L 0) (N (L 0) (L 432)))) (N (N (L 0) (N (L 0) (L 360))) (N (N (L 0) (L 288)) (N (L 216) (L 144))))) (N (N (N (L 0) (N (L 0) (L 264))) (N (N (L 0) (L 204)) (L 144))) (N (N (N (L 0) (L 120)) (N (L 72) (L 120))) (N (N (L 0) (L 72)) (L 0))))) (N (N (N (N (L 0) (N (L 0) (L 144))) (N (N (L 0) (L 108)) (N (L 72) (L 144)))) (N (N (N (L 0) (L 60)) (N (L 36) (L 108))) (N (N (L 0) (L 60)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 72))) (N (N (L 0) (L 36)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (N (L 0) (L 144)))) (N (N (L 0) (N (L 0) (L 96))) (N (N (L 0) (L 48)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 48))) (N (N (L 0) (L 24)) (L 0))) (L 0))) (L 0)))))) (N (N (N (N (N (L 0) (N (N (L 0) (N (N (L 0) (N (L 0) (L 48))) (N (N (L 0) (L 96)) (N (L 144) (L 0))))) (N (N (N (L 0) (N (L 0) (L 96))) (N (N (L 0) (L 192)) (N (L 288) (L 0)))) (N (N (N (L 0) (L 288)) (N (L 432) (L 0))) (N (N (L 576) (L 0)) (L 0)))))) (N (N (N (L 0) (N (N (L 0) (N (L 0) (L 72))) (N (N (L 0) (L 144)) (N (L 216) (L 0))))) (N (N (N (L 0) (N (L 0) (L 120))) (N (N (L 0) (L 204)) (N (L 288) (L 72)))) (N (N (N (L 0) (L 264)) (N (L 360) (L 120))) (N (N (L 432) (L 144)) (N (L 144) (L 0)))))) (N (N (N (N (L 0) (N (L 0) (L 144))) (N (N (L 0) (L 216)) (N (L 288) (L 144)))) (N (N (N (L 0) (L 240)) (N (L 288) (L 216))) (N (N (L 288) (L 240)) (N (L 216) (L 0))))) (N (N (N (N (L 0) (L 216)) (N (L 216) (L 288))) (N (N (L 144) (L 288)) (N (L 216) (L 0)))) (N (N (N (L 0) (L 288)) (N (L 144) (L 0))) (L 0)))))) (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L 72))) (N (N (L 0) (L 144)) (N (L 216) (L 0))))) (N (N (N (L 0) (N (L 0) (L 112))) (N (N (L 0) (L 176)) (N (L 240) (L 120)))) (N (N (N (L 0) (L 208)) (N (L 264) (L 208))) (N (N (L 288) (L 264)) (N (L 288) (L 0)))))) (N (N (N (N (L 0) (N (L 0) (L 120))) (N (N (L 0) (L 168)) (L 216))) (N (N (N (L 0) (L 176)) (N (L 204) (L 280))) (N (N (L 192) (L 304)) (N (L 288) (L 48))))) (N (N (N (N (L 0) (L 144)) (N (L 144) (L 320))) (N (N (L 96) (L 304)) (N (L 240) (L 72)))) (N (N (N (L 0) (L 264)) (N (L 144) (L 72))) (N (N (L 0) (L 48)) (L 0)))))) (N (N (N (N (N (L 0) (N (L 0) (L 96))) (N (N (L 0) (L 120)) (N (L 144) (L 288)))) (N (N (N (L 0) (L 112)) (N (L 120) (L 320))) (N (N (L 96) (L 320)) (N (L 288) (L 96))))) (N (N (N (N (L 0) (L 72)) (N (L 72) (L 320))) (N (N (L 48) (L 280)) (N (L 216) (L 120)))) (N (N (N (L 0) (L 208)) (N (L 120) (L 112))) (N (N (L 0) (L 72)) (L 0))))) (N (N (N (N (L 0) (N (L 0) (L 288))) (N (N (L 0) (L 216)) (L 144))) (N (N (N (L 0) (L 120)) (N (L 72) (L 120))) (N (N (L 0) (L 72)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 96))) (N (N (L 0) (L 48)) (L 0))) (L 0)))))) (N (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (L 48))) (N (N (L 0) (L 96)) (N (L 144) (L 0))))) (N (N (N (L 0) (N (L 0) (L 72))) (N (N (L 0) (L 108)) (L 144))) (N (N (N (L 0) (L 120)) (N (L 144) (L 264))) (N (N (L 144) (L 360)) (N (L 432) (L 0)))))) (N (N (N (N (L 0) (N (L 0) (L 72))) (N (N (L 0) (L 96)) (N (L 120) (L 240)))) (N (N (N (L 0) (L 96)) (N (L 108) (L 304))) (N (N (L 96) (L 344)) (N (L 360) (L 96))))) (N (N (N (N (L 0) (L 72)) (N (L 72) (L 320))) (N (N (L 48) (L 304)) (N (L 264) (L 144)))) (N (N (N (L 0) (L 240)) (L 144)) (N (N (L 0) (L 96)) (L 0)))))) (N (N (N (N (N (L 0) (N (L 0) (L 48))) (N (N (L 0) (L 60)) (N (L 72) (L 288)))) (N (N (N (L 0) (L 56)) (N (L 60) (L 304))) (N (N (L 48) (L 304)) (N (L 288) (L 192))))) (N (N (N (N (L 0) (L 36)) (N (L 36) (L 280))) (N (N (L 24) (L 248)) (L 204))) (N (N (N (L 0) (L 176)) (N (L 108) (L 176))) (N (N (L 0) (L 108)) (L 0))))) (N (N (N (N (L 0) (N (L 0) (L 216))) (N (N (L 0) (L 168)) (N (L 120) (L 216)))) (N (N (N (L 0) (L 96)) (N (L 60) (L 168))) (N (N (L 0) (L 96)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 120))) (N (N (L 0) (L 60)) (L 0))) (L 0))))) (N (N (N (N (N (L 0) (N (L 0) (N (L 0) (L 288)))) (N (N (L 0) (N (L 0) (L 264))) (N (N (L 0) (L 240)) (N (L 216) (L 288))))) (N (N (N (L 0) (N (L 0) (L 208))) (N (N (L 0) (L 176)) (N (L 144) (L 264)))) (N (N (N (L 0) (L 112)) (N (L 72) (L 208))) (N (N (L 0) (L 120)) (L 0))))) (N (N (N (N (L 0) (N (L 0) (L 120))) (N (N (L 0) (L 96)) (N (L 72) (L 240)))) (N (N (N (L 0) (L 56)) (N (L 36) (L 176))) (N (N (L 0) (L 96)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 112))) (N (N (L 0) (L 56)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (N (L 0) (L 216)))) (N (N (L 0) (N (L 0) (L 144))) (N (N (L 0) (L 72)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 72))) (N (N (L 0) (L 36)) (L 0))) (L 0))) (L 0))))) (N (N (N (N (N (L 0) (N (N (L 0) (N (L 0) (N (L 0) (L 144)))) (N (N (L 0) (N (L 0) (L 288))) (N (N (L 0) (L 432)) (N (L 576) (L 0)))))) (N (N (N (L 0) (N (L 0) (N (L 0) (L 216)))) (N (N (L 0) (N (L 0) (L 288))) (N (N (L 0) (L 360)) (N (L 432) (L 144))))) (N (N (N (L 0) (N (L 0) (L 288))) (N (N (L 0) (L 288)) (N (L 288) (L 216)))) (N (N (N (L 0) (L 216)) (N (L 144) (L 216))) (N (N (L 0) (L 144)) (L 0)))))) (N (N (N (N (L 0) (N (L 0) (N (L 0) (L 216)))) (N (N (L 0) (N (L 0) (L 240))) (N (N (L 0) (L 264)) (L 288)))) (N (N (N (L 0) (N (L 0) (L 216))) (N (N (L 0) (L 204)) (N (L 192) (L 288)))) (N (N (N (L 0) (L 144)) (N (L 96) (L 240))) (N (N (L 0) (L 144)) (L 0))))) (N (N (N (N (L 0) (N (L 0) (L 144))) (N (N (L 0) (L 120)) (N (L 96) (L 288)))) (N (N (N (L 0) (L 72)) (N (L 48) (L 216))) (N (N (L 0) (L 120)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 144))) (N (N (L 0) (L 72)) (L 0))) (L 0))))) (N (N (N (N (N (L 0) (N (L 0) (N (L 0) (L 144)))) (N (N (L 0) (N (L 0) (L 144))) (N (N (L 0) (L 144)) (N (L 144) (L 432))))) (N (N (N (L 0) (N (L 0) (L 120))) (N (N (L 0) (L 108)) (N (L 96) (L 360)))) (N (N (N (L 0) (L 72)) (N (L 48) (L 264))) (N (N (L 0) (L 144)) (L 0))))) (N (N (N (N (L 0) (N (L 0) (L 72))) (N (N (L 0) (L 60)) (N (L 48) (L 288)))) (N (N (N (L 0) (L 36)) (N (L 24) (L 204))) (N (N (L 0) (L 108)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 120))) (N (N (L 0) (L 60)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (N (L 0) (L 216)))) (N (N (L 0) (N (L 0) (L 144))) (N (N (L 0) (L 72)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 72))) (N (N (L 0) (L 36)) (L 0))) (L 0))) (L 0)))) (N (N (N (N (N (L 0) (N (L 0) (N (L 0) (N (L 0) (L 576))))) (N (N (L 0) (N (L 0) (N (L 0) (L 432)))) (N (N (L 0) (N (L 0) (L 288))) (N (N (L 0) (L 144)) (L 0))))) (N (N (N (L 0) (N (L 0) (N (L 0) (L 288)))) (N (N (L 0) (N (L 0) (L 192))) (N (N (L 0) (L 96)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 96))) (N (N (L 0) (L 48)) (L 0))) (L 0)))) (N (N (N (N (L 0) (N (L 0) (N (L 0) (L 144)))) (N (N (L 0) (N (L 0) (L 96))) (N (N (L 0) (L 48)) (L 0)))) (N (N (N (L 0) (N (L 0) (L 48))) (N (N (L 0) (L 24)) (L 0))) (L 0))) (L 0))) (L 0)))))

private theorem check_ways3 :
    checkWords (fun w => ways 1 w == ways3Tree.get 0 w) 3 [] = true := by
  decide +kernel

private theorem check_ways6 :
    checkWords (fun w => waysStep ways3Tree w == ways6Tree.get 0 w) 6 [] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways9 :
    checkWords (fun w => waysStep ways6Tree w == ways9Tree.get 0 w) 9 [] = true := by
  decide +kernel

private def checkWays12 (w : List Bool) : Bool :=
  waysStep ways9Tree w == ways12Tree.get 0 w

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_0 :
    checkWords checkWays12 8 [false, false, false, false] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_1 :
    checkWords checkWays12 8 [false, false, false, true] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_2 :
    checkWords checkWays12 8 [false, false, true, false] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_3 :
    checkWords checkWays12 8 [false, false, true, true] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_4 :
    checkWords checkWays12 8 [false, true, false, false] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_5 :
    checkWords checkWays12 8 [false, true, false, true] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_6 :
    checkWords checkWays12 8 [false, true, true, false] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_7 :
    checkWords checkWays12 8 [false, true, true, true] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_8 :
    checkWords checkWays12 8 [true, false, false, false] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_9 :
    checkWords checkWays12 8 [true, false, false, true] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_10 :
    checkWords checkWays12 8 [true, false, true, false] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_11 :
    checkWords checkWays12 8 [true, false, true, true] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_12 :
    checkWords checkWays12 8 [true, true, false, false] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_13 :
    checkWords checkWays12 8 [true, true, false, true] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_14 :
    checkWords checkWays12 8 [true, true, true, false] = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check_ways12_15 :
    checkWords checkWays12 8 [true, true, true, true] = true := by
  decide +kernel

private theorem checkWords_pair {p : List Bool → Bool} {n : Nat} {w : List Bool}
    (h0 : checkWords p n (false :: w) = true) (h1 : checkWords p n (true :: w) = true) :
    checkWords p (n + 1) w = true := by
  rw [checkWords, Bool.and_eq_true]
  exact ⟨h0, h1⟩

private theorem check_ways12_all :
    checkWords checkWays12 12 [] = true :=
  checkWords_pair
    (checkWords_pair
      (checkWords_pair (checkWords_pair check_ways12_0 check_ways12_8)
                       (checkWords_pair check_ways12_4 check_ways12_12))
      (checkWords_pair (checkWords_pair check_ways12_2 check_ways12_10)
                       (checkWords_pair check_ways12_6 check_ways12_14)))
    (checkWords_pair
      (checkWords_pair (checkWords_pair check_ways12_1 check_ways12_9)
                       (checkWords_pair check_ways12_5 check_ways12_13))
      (checkWords_pair (checkWords_pair check_ways12_3 check_ways12_11)
                       (checkWords_pair check_ways12_7 check_ways12_15)))

private theorem ways1_eq (w : List Bool) (hw : w.length = 3) :
    ways 1 w = ways3Tree.get 0 w := by
  have h := checked check_ways3 w hw
  simpa only [List.append_nil, beq_iff_eq] using h

private theorem ways2_eq (w : List Bool) (hw : w.length = 6) :
    ways 2 w = ways6Tree.get 0 w := by
  rw [ways_succ_eq_step (k := 1) ways1_eq w hw]
  have h := checked check_ways6 w hw
  simpa only [List.append_nil, beq_iff_eq] using h

theorem ways3_eq (w : List Bool) (hw : w.length = 9) :
    ways 3 w = ways9Tree.get 0 w := by
  rw [ways_succ_eq_step (k := 2) ways2_eq w hw]
  have h := checked check_ways9 w hw
  simpa only [List.append_nil, beq_iff_eq] using h

theorem ways4_eq (w : List Bool) (hw : w.length = 12) :
    ways 4 w = ways12Tree.get 0 w := by
  rw [ways_succ_eq_step (k := 3) ways3_eq w hw]
  have h := checked check_ways12_all w hw
  simpa only [List.append_nil, checkWays12, beq_iff_eq] using h

private theorem check_ways9_even :
    checkWords (fun w => Nat.mod (ways9Tree.get 0 w) 2 == 0) 9 [] = true := by
  decide +kernel

private theorem check_ways12_even :
    checkWords (fun w => Nat.mod (ways12Tree.get 0 w) 2 == 0) 12 [] = true := by
  decide +kernel

theorem ways3_even (w : List Bool) (hw : w.length = 9) :
    Nat.mod (ways 3 w) 2 = 0 := by
  rw [ways3_eq w hw]
  have h := checked check_ways9_even w hw
  simpa only [List.append_nil, beq_iff_eq] using h

theorem ways4_even (w : List Bool) (hw : w.length = 12) :
    Nat.mod (ways 4 w) 2 = 0 := by
  rw [ways4_eq w hw]
  have h := checked check_ways12_even w hw
  simpa only [List.append_nil, beq_iff_eq] using h

end SierksmaThirteen
