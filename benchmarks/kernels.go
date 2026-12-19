package main

import (
	"fmt"
	"math"
	"os"
	"strconv"
)

func dot(group, steps, seed uint32) uint32 {
	var total uint32
	for lane := uint32(0); lane < 64; lane++ {
		row := (group*64 + lane) & 65535
		a := row*37 + seed
		b := (row * 13) ^ (seed >> 16)
		var score uint32
		for j := uint32(0); j < steps; j++ {
			x := ((a + j*109) >> 3) & 255
			y := (b + j*47) & 255
			score += x * y
		}
		total += score * (2*row + 1)
	}
	return total
}

func nearest(group, steps, seed uint32) uint32 {
	var total uint32
	for lane := uint32(0); lane < 64; lane++ {
		row := (group*64 + lane) & 65535
		x := (row*37 + seed) & 4095
		y := (((row * 83) >> 4) ^ (seed >> 16)) & 4095
		best := uint32(math.MaxUint32)
		for j := uint32(0); j < steps; j++ {
			dx := x - ((j*113 + (seed >> 8)) & 4095)
			dy := y - ((j*67 + seed) & 4095)
			best = min(best, dx*dx+dy*dy)
		}
		total += best * (2*row + 1)
	}
	return total
}

func spring(group, steps, seed uint32) uint32 {
	var total uint32
	for lane := uint32(0); lane < 64; lane++ {
		row := (group*64 + lane) & 65535
		x := float32((row*17+seed)&65535)/32768 - 1
		v := float32(((row*29)^(seed>>16))&255)/4096 - 0.03125
		for j := uint32(0); j < steps; j++ {
			v = float32(float32(v-float32(x*0.015625)) * 0.99609375)
			x = float32(x + v)
		}
		total += math.Float32bits(x) * (2*row + 1)
	}
	return total
}

func word(text string) uint32 {
	v, err := strconv.ParseUint(text, 10, 32)
	if err != nil {
		panic(err)
	}
	return uint32(v)
}

func main() {
	if len(os.Args) != 5 {
		os.Exit(2)
	}
	var work func(uint32, uint32, uint32) uint32
	switch os.Args[1] {
	case "dot":
		work = dot
	case "nearest":
		work = nearest
	case "spring":
		work = spring
	default:
		os.Exit(2)
	}
	groups, steps, seed := word(os.Args[2]), word(os.Args[3]), word(os.Args[4])
	workers := word(os.Getenv("ROTAS_THREADS"))
	if workers == 0 || workers > 256 {
		os.Exit(2)
	}
	boundary := func(k uint32) uint32 {
		return uint32(uint64(groups) * uint64(k) / uint64(workers))
	}
	partial := func(k uint32) uint32 {
		var result uint32
		end := boundary(k + 1)
		for g := boundary(k); g < end; g++ {
			result += work(g, steps, seed)
		}
		return result
	}
	done := make(chan uint32, workers-1)
	for k := uint32(1); k < workers; k++ {
		go func(worker uint32) { done <- partial(worker) }(k)
	}
	total := partial(0)
	for k := uint32(1); k < workers; k++ {
		total += <-done
	}
	fmt.Println(total)
}
